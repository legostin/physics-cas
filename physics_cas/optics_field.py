"""Export one verified rational realization, preserving relative field normalizations."""

from fractions import Fraction as Q

import sympy as sp

from .contrast import dot
from .drive_models import integer
from .optics_models import AXES, check
from .products import Band, Log, fit


def approximate(v):
    """A deterministic seed. All acceptance tests below are exact."""
    q, n = Q(v[0]), v[1]
    if n == 1:
        return q
    scale = 10**12
    a, _ = sp.integer_nthroot(q.numerator * scale**n // q.denominator, n)
    return Q(a, scale)


def representative(rows, point):
    for divisor in (2, 4, 0):
        if divisor:
            sub = []
            for r in rows:
                margin = (r.hi - r.lo) / divisor
                sub.append(Band(r.name, r.row, r.lo + margin, r.hi - margin))
            candidate = fit(sub).get("point")
            if not candidate:
                continue
        else:
            candidate = point
        seed = list(map(approximate, candidate))
        for d in (*range(1, 33), 64, 256, 1024, None):
            values = [v.limit_denominator(d) if d else v for v in seed]
            if min(values) <= 0:
                continue
            logs = list(map(Log, values))
            if all(Log(r.lo) <= dot(r.row, logs) <= Log(r.hi) for r in rows):
                return values
    raise ValueError("Не удалось выбрать рациональный пример внутри области")


def fields(p, stage, records, settings):
    check(isinstance(settings, dict) and set(settings) == {"model", "branch", "state", "axis"})
    name = settings["model"]
    m = p.models[name]
    i = integer(settings["branch"], 0, len(records) - 1)
    branch = stage["models"][name]["branches"][i]
    check(branch["status"] == "compatible", "Для экспорта нужен подтверждённый пример")
    rows = m.rows(records[i], True)
    parameters = representative(rows, branch["point"])
    point = list(map(Log, parameters))
    axis = settings["axis"]
    check(axis in tuple(AXES))
    prefix = settings["state"] + "."
    names = ["u", "A", "B"]
    terms = []
    for field, pol in zip(names, "s" + AXES.replace(axis, ""), strict=True):

        def value(tag, pol=pol):
            return dot(m.vector(prefix + tag + axis + pol), point)

        n, y = value("N"), value("Y")
        # Y*N and Y/N are rational even when the index itself is irrational.
        coeff = []
        for t in (y + n, y - n):
            v, k = t.show()
            check(k == 1)
            coeff.append(v)
        terms.append(f"(({coeff[0]})*{field}_t^2-({coeff[1]})*{field}_{axis}^2)/2")
    return {
        "axes": ["t", axis],
        "fields": names,
        "degree": 2,
        "translations": True,
        "lagrangian": "+".join(terms),
    }
