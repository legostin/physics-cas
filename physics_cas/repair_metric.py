"""Can a repaired Binet equation come from one asymptotically flat metric?"""

import json

import sympy as sp

from .expressions import symbols
from .repair_models import check, read


def family(result, coordinates, model, coefficients):
    """The same polynomial test accepts either exact or symbolic coefficients."""
    p = read(result["input"])
    check(
        len(coordinates) == 2 and len(set(coordinates)) == 2 and set(coordinates) <= set(p.names),
        "Укажите разные переменные u и b",
    )
    check(
        not any(g["offset"] for g in result["input"]["series"]),
        "Для восстановления метрики нужен абсолютный отклик",
    )
    ix, ib = map(p.names.index, coordinates)
    check(
        p.units[ix] == p.target and any(p.target) and p.units[ib] == tuple(2 * x for x in p.target),
        "Ожидаются размерности [y]=[u] и [b]=[u]²",
    )
    xs = symbols(list(p.names))
    u, b = xs[ix], xs[ib]
    y = sp.S.Zero
    terms = [(c, p.terms[i]) for i, c in zip(model["ids"], coefficients, strict=True)]
    for c, t in [*p.base, *terms]:
        check(min(t.powers) >= 0, "Нужен полиномиальный отклик")
        y += c * t.value(xs)
    y = sp.expand(y)
    slope = sp.diff(y, b).subs(b, 0)
    # Polynomial antiderivative with f(0)=1. Higher powers of b will
    # survive in the defect and cannot disappear via an arbitrary fit.
    f = 1 - 2 * sum(c * u ** (k + 1) / (k + 1) for (k,), c in sp.Poly(slope, u).terms())
    residual = sp.expand(y - u + sp.diff((u**2 + b) * f, u) / 2)
    return xs, y, f, residual


def reconstruct(result, coordinates):
    check(len(result["models"]) == 1, "Для метрики требуется одна минимальная формула")
    model = result["models"][0]
    check(
        all(l == h for l, h in (v["range"] for v in model["coefficients"])),
        "Данные не определяют коэффициенты точно",
    )
    _, y, f, residual = family(
        result, coordinates, model, list(map(sp.Rational, model["training"]["point"]))
    )
    u = sp.Symbol(coordinates[0])
    return {
        "coordinates": list(coordinates),
        "response": str(y),
        "candidate": str(sp.expand(f)),
        "defect": str(sp.factor(residual)),
        "compatible": residual == 0,
        "acceleration": str(sp.expand(y - u)),
    }


def export(result):
    metric = result["metric"]
    check(metric["compatible"], "Общая метрика не прошла проверку")
    u = metric["coordinates"][0]
    names = result["input"]["variables"]
    w = next(v for v in ["w", *(f"w{i}" for i in range(len(names)))] if v not in names)
    params = [n for n in names if n != u]
    return (
        'kind = "flow"\n'
        f"variables = {json.dumps([u, w])}\n"
        f"parameters = {json.dumps(params)}\n"
        f"rates = {json.dumps([w, metric['acceleration']])}\n"
        "degree = 4\n"
    )
