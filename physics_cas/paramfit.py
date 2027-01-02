"""Eliminate constant linear coefficients from equations A w = b(k) over Q.

The nonlinear dependence on one shared parameter k is polynomial. The
certificate contains both an obstruction and a constructive right inverse
modulo that obstruction. It works over the reals, including exceptional k.
"""

import json
from copy import deepcopy
from fractions import Fraction

import sympy as sp

from . import lab
from .rescale import rat

FORMAT = "physics-cas/paramfit/1"
K = sp.Symbol("k")


def check(test, why="Повреждённый сертификат полиномиальной подгонки"):
    if not test:
        raise ValueError(why)


def table(data):
    check(type(data) is dict and data.keys() == {"features", "rhs"}, "Ожидаются features и rhs")
    left, right = data["features"], data["rhs"]
    check(
        type(left) is list and type(right) is list and 1 <= len(left) == len(right) <= 64,
        "Укажите от 1 до 64 пар строк",
    )
    check(
        all(type(row) is list and 1 <= len(row) <= 12 for row in left)
        and all(len(row) == len(left[0]) for row in left),
        "Ожидается прямоугольная таблица из 1–12 столбцов",
    )
    check(
        all(type(row) is list and 1 <= len(row) <= 13 for row in right),
        "Запишите коэффициенты от постоянного члена до степени не выше 12",
    )
    matrix = sp.Matrix([[sp.Rational(rat(v)) for v in row] for row in left])
    return matrix, [poly(map(rat, row)) for row in right]


def poly(a):
    return sp.Poly.from_list(list(reversed(list(a))), gens=K, domain=sp.QQ)


def unpack(values):
    check(type(values) is list and values and all(type(x) is str for x in values))
    p = poly(Fraction(x) for x in values)
    check(pack(p) == values)
    return p


def pack(q):
    return list(map(str, reversed(q.all_coeffs())))


def combination(weights, terms):
    return sum((p * x for x, p in zip(weights, terms, strict=True) if x), poly([0]))


def bezout(polys):
    """Find the monic gcd and a polynomial combination of the original rows."""
    g = poly([0])
    coefficients = [g] * len(polys)
    for i, p in enumerate(polys):
        if p.is_zero:
            continue
        if g.is_zero:
            coefficients[i] = poly([1 / p.LC()])
            g = p.monic()
        else:
            u, v, g = g.gcdex(p)
            coefficients = [c * u for c in coefficients]
            coefficients[i] = v
        if g.is_one:
            break
    return g, coefficients


def solve(A, B):
    # A generalized inverse J from a nonsingular pivot block. No parameter pivot.
    rows = list(A.T.rref()[1])
    cols = list(A.rref()[1])
    J = sp.zeros(A.cols, A.rows)
    if rows:
        basis = A[rows, cols].inv()
        for i, column in enumerate(cols):
            for j, row in enumerate(rows):
                J[column, row] = basis[i, j]
    candidate = [combination(J.row(i), B) for i in range(A.cols)]
    obstruction = sp.eye(A.rows) - A * J
    gaps = [combination(obstruction.row(i), B) for i in range(A.rows)]
    g, lift = bezout(gaps)
    dual = [combination(obstruction.col(i), lift) for i in range(A.rows)]
    if not g.is_zero:
        candidate = [c.rem(g) for c in candidate]
    residual = [b - combination(A.row(i), candidate) for i, b in enumerate(B)]
    factors = [r.exquo(g) for r in residual] if not g.is_zero else [poly([0])] * A.rows
    return {
        "rank": len(rows),
        "rows": rows,
        "columns": cols,
        "condition": pack(g),
        "solution": list(map(pack, candidate)),
        "multipliers": list(map(pack, factors)),
        "dual": list(map(pack, dual)),
    }


def classification(g):
    if g.is_zero:
        return {"status": "free", "real_count": None, "rational": []}
    count = int(g.count_roots(-sp.oo, sp.oo)) if g.degree() > 0 else 0
    return {
        "status": "impossible" if not count else "unique" if count == 1 else "multiple",
        "real_count": count,
        "rational": list(map(str, sorted(g.ground_roots()))),
    }


def sparse(row):
    """When the weights are unique at every k, find sparsest real specializations.

    A nonconstant irreducible rational factor either has no real roots or
    all of its real roots kill exactly the same subset of weights.
    """
    if row["free_weights"] or row["condition"] != ["0"]:
        return None
    vanish = {}
    support = 0
    for i, coeff in enumerate(row["solution"]):
        u = unpack(coeff)
        if u.is_zero:
            continue
        support += 1
        for q, _ in u.factor_list()[1]:
            if q.count_roots(-sp.oo, sp.oo):
                vanish.setdefault(q.monic(), []).append(i)
    if not vanish:
        return {"generic": support, "minimum": support, "condition": ["0"], "drop": []}
    loss = max(map(len, vanish.values()))
    best = [(q, v) for q, v in vanish.items() if len(v) == loss]
    return {
        "generic": support,
        "minimum": support - loss,
        "condition": pack(sp.prod(q for q, _ in best)),
        "drop": [{"factor": pack(q), "indices": v} for q, v in best],
    }


def study(data):
    A, B = table(data)
    outcome = solve(A, B)
    row = (
        {"format": FORMAT, "input": deepcopy(data), "free_weights": A.cols - outcome["rank"]}
        | outcome
        | classification(unpack(outcome["condition"]))
    )
    return row | {"sparse": sparse(row)}


def verify(row):
    """Check both implications by exact polynomial identities, without refitting."""
    A, B = table(row["input"])
    g = unpack(row["condition"])
    check(g.is_zero or g.LC() == 1)
    x, y, z = ([unpack(v) for v in row[k]] for k in ("solution", "dual", "multipliers"))
    check(len(x) == A.cols and len(y) == len(z) == A.rows)
    for i, b in enumerate(B):
        check(
            (b - combination(A.row(i), x)) == g * z[i], "Заявленное решение не удовлетворяет данным"
        )
    check(combination(B, y) == g, "Нарушено тождество Безу")
    for j in range(A.cols):
        check(combination(A.col(j), y).is_zero, "Не исключён линейный коэффициент")
    r = row["rank"]
    check(type(r) is int and 0 <= r <= min(A.shape))
    check(type(row["free_weights"]) is int and row["free_weights"] == A.cols - r and A.rank() == r)
    for indices, upper in ((row["rows"], A.rows), (row["columns"], A.cols)):
        check(len(indices) == r and all(type(i) is int and 0 <= i < upper for i in indices))
    if r:
        check(A[row["rows"], row["columns"]].det() != 0)
    for key, want in classification(g).items():
        check(lab.encode(row[key]) == lab.encode(want))


def audit(row):
    check(type(row) is dict and row.get("format") == FORMAT)
    try:
        verify(row)
        check(lab.encode(row["sparse"]) == lab.encode(sparse(row)))
        check(
            row.keys()
            == {
                "input",
                "format",
                "solution",
                "multipliers",
                "dual",
                "rank",
                "rows",
                "columns",
                "condition",
                "free_weights",
                "real_count",
                "rational",
                "status",
                "sparse",
            }
        )
    except (TypeError, LookupError, AttributeError, ArithmeticError) as exc:
        raise ValueError("Повреждённый отчёт подгонки") from exc
    return row


def replay(path):
    row = audit(json.loads(path.read_text()))
    check(lab.encode(study(row["input"])) == lab.encode(row), "Повторный расчёт дал другой ответ")
    return row


def observe(row, extra):
    data = audit(row)["input"]
    table(extra)
    return study({k: data[k] + extra[k] for k in data})


def summary(row):
    print("Ранг системы", row["rank"], "· свободных коэффициентов", row["free_weights"])
    print("Условие на k", unpack(row["condition"]).as_expr(), "= 0")
    if row["real_count"] is not None:
        print("Различных вещественных решений", row["real_count"])
    if row["rational"]:
        print("Рациональные значения k", ", ".join(row["rational"]))
    if row["sparse"]:
        s = row["sparse"]
        print(
            "Минимум ненулевых весов", s["minimum"], "при", unpack(s["condition"]).as_expr(), "= 0"
        )
    if row["status"] != "impossible":
        print(
            "Одно решение для весов", *[str(unpack(x).as_expr()) for x in row["solution"]], sep="  "
        )


def main(argv):
    from . import paramfit_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "paramfit",
        "Исключить линейные веса и найти допустимые значения общего параметра",
        study=study,
        replay=replay,
        observe=observe,
        audit=audit,
        summary=summary,
        proofs=paramfit_lean,
    )
