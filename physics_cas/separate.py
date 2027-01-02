"""Infer separation constraints in unknown rational coordinates."""

import json

import sympy as sp

from . import lab
from .copy_algebra import check
from .identities import primitive_kernel
from .separate_map import compile_map, poly

FORMAT = "physics-cas/separate/1"
SCOPE = (
    "Two independently varying profiles, commuting coordinates, characteristic zero. "
    "All nonzero conditions apply in the field of the model. The matrix is exact "
    "for constant weights in that chart. Its universal kernel uses rational weights "
    "valid identically in the unbound parameters. Local differential tests do not "
    "imply existence of a global branch or an underlying physical field."
)


def show(e):
    return str(sp.factor(e))


def universal(c):
    """Exact rational kernel, comparing coefficients in the parameters too."""
    n = len(c.terms)
    if not c.rows:
        return sp.eye(n).tolist()
    rows = []
    for row in c.rows.values():
        if not c.params:
            rows.append(row)
            continue
        table = [sp.Poly(v, *c.params, domain=sp.QQ).as_dict() for v in row]
        rows.extend(
            [d.get(key, sp.S.Zero) for d in table]
            for key in sorted(set().union(*[x.keys() for x in table]))
        )
    return list(primitive_kernel(sp.Matrix(rows)))


def zero_parameters(c, index):
    """Extract necessary zeros from single powers and test sufficiency."""
    entries = [row[index] for row in c.rows.values()]
    forced = set()
    while True:
        sub = {x: sp.S.Zero for x in forced}
        more = set()
        for orig in entries:
            a = poly(orig.xreplace(sub))
            if a.is_number and a != 0:
                return {"kind": "never", "necessary_zero": []}
            if len(a.free_symbols) == 1:
                unknown = next(iter(a.free_symbols))
                if sp.Poly(a, unknown).is_monomial:
                    more.add(unknown)
        if more <= forced:
            break
        forced.update(more)
    complete = all(poly(x.xreplace(sub)) == 0 for x in entries)
    return {"kind": "iff" if complete else "partial", "necessary_zero": sorted(map(str, forced))}


def dependence(c, weights):
    """Classify each universal representative, including trivial relations."""
    directions = []
    for w, term in zip(weights, c.terms, strict=True):
        f = term.expr
        second = c.q.den**2 * (c.p.a * f.b - c.p.b * f.a)
        den = c.jac * f.den * (f.num if term.mode == "logarithmic" else f.den)
        directions.append((w * term.slope.value(), w * second / den))
    rates = [sp.cancel(sum(x)) for x in zip(*directions, strict=True)]
    kind = {
        (False, False): "constant",
        (True, False): "first",
        (False, True): "second",
        (True, True): "both",
    }[tuple(v != 0 for v in rates)]
    return {"kind": kind, "slopes": list(map(show, rates))}


def study(data):
    c = compile_map(data)
    report = {
        "format": FORMAT,
        "scope": SCOPE,
        "input": data,
        "free": list(map(str, c.params)),
        "profiles": [show(x.value()) for x in (c.p, c.q)],
        "nonzero": [show(x) for x in c.guards],
        "jacobian_numerator": show(c.jac),
        "weights": [k for k, _, _ in c.inputs],
    }
    if c.jac == 0:
        return report | {
            "status": "singular",
            "laws": [],
            "dependence": [],
            "matrix": [],
            "candidates": [],
        }
    basis = universal(c)
    laws = []
    for row in basis:
        check(any(x != 0 for x in row))
        check(poly(sum(a * b for a, b in zip(row, c.columns, strict=True))) == 0)
        laws.append(list(map(str, row)))
    profiles = []
    for i, t in enumerate(c.terms):
        profiles.append(
            {
                "name": t.label,
                "mode": t.mode,
                "observation": show(t.expr.value()),
                "slope": show(t.slope.value()),
                "response": show(t.response.value()),
                "mixed": show(sp.cancel(t.response.value() * c.q.den**2 / c.jac)),
                "column": show(c.columns[i]),
                "individual": zero_parameters(c, i),
            }
        )
    matrix = [{"powers": list(m), "row": list(map(show, x))} for m, x in c.rows.items()]
    return report | {
        "candidates": profiles,
        "matrix": matrix,
        "denominator": show(c.denominator),
        "response_factor": show(c.q.den**2 / c.jac),
        "laws": laws,
        "dependence": [dependence(c, w) for w in basis],
        "status": "found" if laws else "conditional" if c.params else "excluded",
    }


def audit(row):
    check(type(row) is dict and row.get("format") == FORMAT)
    try:
        expected = study(row["input"])
        check(lab.encode(expected) == lab.encode(row), "Изменены формулы или ответ")
    except (LookupError, AttributeError, TypeError, ArithmeticError) as exc:
        raise ValueError("Ошибка структуры отчёта") from exc
    return row


def replay(path):
    return audit(json.loads(path.read_text()))


def observe(row, extra):
    data = audit(row)["input"]
    check(
        type(extra) is dict
        and extra
        and extra.keys() <= {"fix", "additive", "logarithmic", "degree"}
    )
    return study(data | extra)


def summary(row):
    print("Профили", *row["profiles"])
    if row["status"] == "singular":
        print("В выбранной модели два профиля не могут меняться независимо.")
        return
    print("Равенств для весов", len(row["matrix"]))
    for c in row["candidates"]:
        v = c["individual"]
        if v["kind"] == "never":
            print(c["name"], "· разделение невозможно")
        elif v["kind"] == "iff" and not v["necessary_zero"]:
            print(c["name"], "· разделение выполняется во всей области")
        elif v["necessary_zero"]:
            print(
                c["name"],
                "· нулевые параметры",
                *v["necessary_zero"],
                "(достаточно)" if v["kind"] == "iff" else "(необходимо)",
            )
    for law in row["laws"]:
        print("Веса", *law, "·", *row["weights"])
    if not row["laws"]:
        print("Ненулевых универсальных рациональных весов нет.")


def main(argv):
    from . import separate_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "separate",
        "Искать разделимые величины и ограничения на параметры",
        study=study,
        replay=replay,
        observe=observe,
        audit=audit,
        summary=summary,
        proofs=separate_lean,
    )
