"""Compile independent two-reading packets to exact affine constraints."""

from fractions import Fraction as Q

import sympy as sp

from .amplitude_search import F, K, S, U, search
from .bridge_models import num
from .expressions import Expressions, symbols
from .intensity_laws import check, integer


def geometry(raw, masses, base, terms):
    check(isinstance(raw, list) and len(raw) == 4)
    m = masses[integer(raw[0], 0, len(masses) - 1)]
    t, s1, s2 = map(num, raw[1:])
    signals = []
    for s in (s1, s2):
        check(s > 0 and -2 * s * s / (m + 2 * s) < t < 0, "Точка вне открытой физической области")
        u = -s - t
        pol = []
        for f, k in ((0, 2 * s * u - m * t), (2 * t, -m * t)):
            env = {x: sp.Rational(v) for x, v in zip((S, U, F, K), (s, u, f, k), strict=True)}
            pol.append(tuple(Q(v.xreplace(env)) for v in (base, *terms)))
        signals.append(pol)
    return signals


def direct(raw, n):
    check(isinstance(raw, list) and len(raw) == 2)
    readings = []
    for item in raw:
        check(isinstance(item, list) and 1 <= len(item) <= 16)
        pol = []
        for row in item:
            check(isinstance(row, list) and len(row) == n + 1)
            pol.append(tuple(map(num, row)))
        readings.append(pol)
    return readings


def expand(pol):
    m = sp.Matrix(pol)
    return m.T * m


def compile_pairs(spec):
    check(set(spec) in ({"names", "pairs"}, {"amplitude", "pairs"}))
    raw = spec["pairs"]
    check(isinstance(raw, dict) and 1 <= len(raw) <= 40)
    symbols(list(raw))
    if "amplitude" in spec:
        model = spec["amplitude"]
        check(isinstance(model, dict) and "spin" in model and "probes" not in model)
        r, terms = search(model)
        j, h = model["spin"]
        check(r["status"] == "found" and j == h and r["bose"])
        masses = list(map(Q, r["four_dimensional"]["masses2"]))
        names = r["four_dimensional"]["independent"]
        basis = [terms[name] for name in names]
        lang = Expressions([S, U, F, K])
        base = lang.parse(r["numerator"]) / lang.parse(r["denominator"])
    else:
        names = spec["names"]
        symbols(names)
        basis = names
    check(1 <= len(names) <= 32)
    pairs = {}
    for key, item in sorted(raw.items()):
        readings = (
            geometry(item, masses, base, basis) if "amplitude" in spec else direct(item, len(names))
        )
        difference = expand(readings[0]) - expand(readings[1])
        check(difference[1:, 1:].is_zero_matrix, f"{key} · квадратичные члены не сокращаются")
        row = [str(2 * x) for x in difference[0, 1:]]
        check(any(map(Q, row)), f"{key} · разность не зависит от параметров")
        pairs[key] = {
            "signals": [[list(map(str, v)) for v in pol] for pol in readings],
            "fixed": str(difference[0, 0]),
            "row": row,
        }
    return {"status": "affine", "names": names, "basis": list(map(str, basis)), "pairs": pairs}


def samples(spec):
    from .repair_models import Band
    from .resilient_models import Sample

    result = compile_pairs(spec["intensity"])
    scans = spec["scans"]
    check(isinstance(scans, dict) and scans.keys() == result["pairs"].keys())
    menu = []
    for key, p in result["pairs"].items():
        item = scans[key]
        check(isinstance(item, list) and len(item) == 4)
        group, first, second, cost = item
        errors = num(first), num(second)
        check(min(errors) >= 0)
        band = Band(key, tuple(map(Q, p["row"])), Q(p["fixed"]), None, sum(errors))
        menu.append(Sample(group, band, cost))
    return result["names"], result["basis"], [], menu, {}


def reading(values):
    check(isinstance(values, list) and len(values) == 2, "Нужны два показания интенсивности")
    return num(values[0]) - num(values[1])
