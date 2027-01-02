"""Search for observable relations by differentiating given dependencies."""

import json
from dataclasses import replace
from fractions import Fraction as Q

import sympy as sp

from . import jet_span, lab
from .copy_algebra import check
from .prolong_model import bounded_expand, compile_system, sparse

FORMAT = "physics-cas/prolong/1"
SCOPE = (
    "Commuting derivatives in characteristic zero. A found relation holds on the guarded "
    "domain. A missing relation may require higher derivatives, other tests or a larger "
    "multiplier space. Existence of an input satisfying every assumption is separate."
)


def equation_name(g, index, key):
    return "_".join([sorted(g)[index], *(key or ())])


def expression(model, law):
    return sum(x * sp.Rational(c) for x, c in zip(model.tests, law["weights"], strict=True))


def identity(model, law):
    """Independently expand a returned polynomial certificate."""
    check(law.keys() == {"weights", "multipliers"})
    check(len(law["weights"]) == len(model.tests))
    left = expression(model, law)
    right = sp.S.Zero
    for i, monomial, scale in law["multipliers"]:
        check(type(i) is int and 0 <= i < len(model.zero))
        term = model.zero[i][2]
        last = -1
        degree = int(sp.Poly(term, *model.variables).total_degree())
        for j, e in monomial:
            check(type(j) is int and last < j < len(model.variables))
            check(type(e) is int and 1 <= e <= model.degree)
            degree += e
            last = j
            term *= model.variables[j] ** e
        check(degree <= model.degree)
        right += term * sp.Rational(scale)
    check(sp.expand(left * model.product - right) == 0, "Ложное полиномиальное тождество")


def solve(data, model):
    def poly(x):
        return sparse(x, model.variables)

    report = jet_span.search(
        [poly(expr) for _, _, expr in model.zero],
        [poly(bounded_expand(x * model.product)) for x in model.tests],
        model.degree,
        len(model.variables),
    )
    for law in report["laws"]:
        identity(model, law)
    status = "found" if report["laws"] else "unresolved"
    if any(
        expression(model, law).is_number and expression(model, law) != 0 for law in report["laws"]
    ):
        status = "inconsistent"
    report.update(
        format=FORMAT,
        input=data,
        scope=SCOPE,
        status=status,
        degree=model.degree,
        variables=list(map(str, model.variables)),
        guard=str(model.product),
        tests=model.labels,
        equations=[
            {
                "jet": equation_name(data["outputs"], i, [data["axes"][j] for j in key]),
                "polynomial": str(expr),
            }
            for i, key, expr in model.zero
        ],
    )
    return report


def base_model(data):
    check(type(data) is dict)
    limit = data.get("max_power", 1)
    check(type(limit) is int and 1 <= limit <= 8, "max_power должен быть от 1 до 8")
    return compile_system({k: v for k, v in data.items() if k != "max_power"})


def powered(model, k):
    if k == 1:
        return model
    d = int(sp.Poly(model.product, *model.variables).total_degree())
    return replace(
        model,
        degree=model.degree + d * (k - 1),
        product=bounded_expand(model.product**k),
    )


def study(data):
    model = base_model(data)
    history = []
    for k in range(1, data.get("max_power", 1) + 1):
        row = solve(data, powered(model, k))
        history.append(
            {
                "power": k,
                "degree": row["degree"],
                "status": row["status"],
                "laws": len(row["laws"]),
                "rows": row["rows"],
            }
        )
        if row["status"] == "inconsistent" or not model.product.free_symbols:
            break
    return row | {"power": k, "history": history}


def audit(row):
    check(type(row) is dict and row.get("format") == FORMAT)
    try:
        data = row["input"]
        expected = study(data)
        check(lab.encode(row) == lab.encode(expected), "Изменённый отчёт поиска")
    except (LookupError, ArithmeticError, TypeError, AttributeError) as exc:
        raise ValueError("Некорректный отчёт о производных") from exc
    return row


def replay(path):
    return audit(json.loads(path.read_text()))


def observe(row, extra):
    data = audit(row)["input"]
    check(
        type(extra) is dict
        and extra
        and extra.keys() <= {"order", "degree", "tests", "guards", "max_power"}
    )
    return study(data | extra)


def summary(row):
    print(
        "Порядок",
        row["input"]["order"],
        "· степень",
        row["degree"],
        "· степень множителя",
        row["power"],
    )
    print("Проверено строк", row["rows"], "· ранг уравнений", row["equation_rank"])
    if row["status"] == "unresolved":
        print("В выбранных пределах соотношений не найдено.")
    elif row["status"] == "inconsistent":
        print("Предпосылки несовместимы. Следствия не описывают реализуемый опыт.")
    for law in row["laws"]:
        terms = [
            f"({c})" if name == "1" else f"({c})·{name}"
            for name, c in zip(row["tests"], law["weights"], strict=True)
            if Q(c)
        ]
        print(" + ".join(terms), "= 0")


def main(argv):
    from . import prolong_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "prolong",
        "Искать проверяемые связи по зависимостям наблюдаемых от координат",
        study=study,
        replay=replay,
        observe=observe,
        audit=audit,
        summary=summary,
        proofs=prolong_lean,
    )
