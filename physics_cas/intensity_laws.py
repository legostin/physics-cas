"""Exact summed helicity intensities and collisions of polynomial interactions."""

from fractions import Fraction as Q

import sympy as sp

from .amplitude_ward import add
from .bridge_models import num

T, Z = sp.symbols("t z")


def check(ok, message="Проверьте постановку задачи intensity"):
    if not ok:
        raise ValueError(message)


def integer(v, lo, hi):
    check(type(v) is int and lo <= v <= hi)
    return v


def settings(spec):
    check({"spin", "degree", "masses2"} <= set(spec))
    h = integer(spec["spin"], 1, 4)
    degree = integer(spec["degree"], h, 23)
    raw = spec["masses2"]
    check(isinstance(raw, list) and 1 <= len(raw) <= 12)
    masses = tuple(map(num, raw))
    check(len(set(masses)) == len(masses) and min(masses) > 0)
    return h, degree, masses


def columns(h, d):
    # The one allowed extra residue for spin two.
    if h == 2:
        yield 1, (0, -1, 0)
    for weight in range(h, d + 1):
        for i in range(h + 1):
            for b in range((weight - h - i) // 2 + 1):
                yield weight, (i, weight - h - i - 2 * b, b)


def law(h, d, entries):
    allowed = {key for _, key in columns(h, d)}
    check(isinstance(entries, list) and len(entries) <= len(allowed))
    result = {}
    for entry in entries:
        check(isinstance(entry, list) and len(entry) == 4)
        key = tuple(entry[:3])
        check(all(type(v) is int for v in key) and key in allowed and key not in result)
        result[key] = num(entry[3])
        check(result[key])
    return result


def dump(table):
    return [[*key, str(v)] for key, v in sorted(table.items()) if v]


def poly(expr):
    return sp.Poly(expr, T, Z, domain=sp.QQ)


def components(h, m, coeff):
    """Multiply both helicity amplitudes by (-1)^(h-1) z t^(h-1)."""
    x, y = {}, {}
    for (i, a, b), c in coeff.items():
        key = a + h - 1, b + 1
        v = (-1) ** (h - 1) * c
        if i == h:
            x[key] = v
        y[key] = y.get(key, 0) + 2 ** (h - i) * (-m) ** i * v
    return (
        poly(2 * Z - m * T) ** h * poly({(0, 0): 1, **x}),
        poly(T**h) * poly({(0, 0): (-m) ** h, **y}),
    )


def total(h, m, coeff):
    a, b = components(h, m, coeff)
    return a**2 + b**2


def derivatives(h, masses, center):
    """Columns of the exact midpoint equation, with the common factor removed."""
    rows = [{} for _ in range(h + 1)]
    for j, m in enumerate(masses):
        a, b = components(h, m, center)
        for i, row in enumerate(rows):
            p = b * poly(T**h) * (2 ** (h - i) * (-m) ** i)
            if i == h:
                p += a * poly(2 * Z - m * T) ** h
            for (k, l), v in p.as_dict().items():
                row[j, k, l] = Q(v)
    return rows


def sweep(h, d, masses, center):
    """Insert whole polynomial columns by grade. Track the first kernel vector."""
    rows = derivatives(h, masses, center)
    pivots, trials, first = {}, {}, {}
    for n, (weight, key) in enumerate(columns(h, d), 1):
        i, a, b = key
        w = {(j, k + a, l + b): v for (j, k, l), v in rows[i].items()}
        hist = {key: Q(1)}
        while w:
            head = min(w)
            if head not in pivots:
                scale = w[head]
                pivots[head] = tuple({k: v / scale for k, v in q.items()} for q in (w, hist))
                break
            scale = -w[head]
            v, u = pivots[head]
            add(w, v, scale)
            add(hist, u, scale)
        else:
            if not first:
                scale = hist[max(hist)]
                first = {k: v / scale for k, v in hist.items()}
        trials[weight] = {"weight": weight, "columns": n, "nullity": n - len(pivots)}
    return list(trials.values()), first


def split(h, d, center, direction):
    branches = {}
    for name, sign in (("left", 1), ("right", -1)):
        c = center.copy()
        add(c, direction, sign)
        branches[name] = dump(c)
        check(law(h, d, branches[name]) == c)
    return branches


def distinguish(h, m, pair):
    """Find a physical point outside the zero set of the polynomial difference."""
    left, right = (total(h, m, c) for c in pair)
    diff = left - right
    if diff.is_zero:
        return None
    # s >= 1 and 0 < -t < 2/(m+2) are inside the open physical strip.
    for j in range(int(diff.degree(T)) + 1):
        t = -1 / (m + 2 + j)
        line = diff.eval(T, t)
        if line.is_zero:
            continue
        for k in range(int(line.degree()) + 1):
            s = Q(1 + k)
            z = -s * (s + t)
            if line.eval(z):
                readings = [
                    str(Q(p.eval({T: t, Z: z})) / (z * t ** (h - 1)) ** 2) for p in (left, right)
                ]
                return {"mass2": str(m), "s": str(s), "t": str(t), "intensities": readings}
    raise ArithmeticError("Не найдено разделяющее измерение")


def requirements(h, d):
    """Compare the sharp mathematical threshold with the z-series solver."""
    return {
        "unique": h + 1 if d >= 6 * h - 1 else min(h, d - h + 1),
        "series": min(h + 1, d - h + 1),
    }


def blind(spec):
    check({"spin", "degree", "masses2"} <= set(spec) <= {"spin", "degree", "masses2", "center"})
    h, d, masses = settings(spec)
    center = law(h, d, spec.get("center", []))
    trials, v = sweep(h, d, masses, center)
    needs = requirements(h, d)
    out = {"trials": trials, "required_masses": needs}
    if not v:
        return out | {
            "status": "injective" if len(masses) >= needs["unique"] else "no_pair_at_center"
        }
    check(len(masses) < needs["unique"], "Найдено противоречие с границей единственности")
    branches = split(h, d, center, v)
    pair = [law(h, d, row) for row in branches.values()]
    for m in masses:
        check(total(h, m, pair[0]) == total(h, m, pair[1]))
    for k in range(1, 2 * h + 2):
        probe = distinguish(h, max(masses) + k, pair)
        if probe:
            break
    check(probe)
    return out | {
        "status": "ambiguous",
        "first_weight": next(row["weight"] for row in trials if row["nullity"]),
        "difference_half": dump(v),
        "branches": branches,
        "next": probe,
    }
