"""Find periodic matter couplings with specified two-field Hessians."""

from fractions import Fraction as Q
from itertools import combinations
from math import gcd

from .levels_models import number
from .relay import named


def check(ok, why="Проверьте параметры периодических функций и копий"):
    if not ok:
        raise ValueError(why)


def tensors(spec):
    if "geometry" in spec:
        from .reciprocity_modes import generate

        check("profile" in spec and "hessians" not in spec)
        geom = spec["geometry"]
        _, models = generate(geom)
        profile = spec["profile"]
        check(isinstance(profile, str) and profile in models["profiles"])
        model = models["profiles"][profile]
        check(model["tracks"] == [1, 1] and "gravity" not in geom["sectors"])
        rows = {"gravity": (Q(1), Q(0), Q(1))}
        for key, (a, b) in sorted(model["wraps"].items()):
            rows[key] = (Q(0), Q(a * b), Q(0))
        return rows, model
    check("hessians" in spec and "profile" not in spec)
    table = spec["hessians"]
    rows = {}
    for key in named(table, 12):
        row = table[key]
        check(isinstance(row, list) and len(row) == 3)
        rows[key] = tuple(map(number, row))
    check(any(any(v) for v in rows.values()))
    return rows, None


def modes(radius):
    check(type(radius) is int and 1 <= radius <= 3)
    result = [(0, 1)]
    for a in range(1, radius + 1):
        result.extend((a, b) for b in range(-radius, radius + 1) if gcd(a, b) == 1)
    return sorted(result, key=lambda v: (v[0] ** 2 + v[1] ** 2, v))


def fit(weights, rows):
    """Solve at most three columns in the three-dimensional space Sym²."""
    n = len(weights)
    m = [
        [Q(f(a, b)) for a, b in weights] + [v[i] for v in rows.values()]
        for i, f in enumerate((lambda a, b: a * a, lambda a, b: a * b, lambda a, b: b * b))
    ]
    for i in range(n):
        pivot = next((k for k in range(i, 3) if m[k][i]), None)
        if pivot is None:
            return None
        m[i], m[pivot] = m[pivot], m[i]
        m[i] = [x / m[i][i] for x in m[i]]
        for k in range(3):
            if k != i:
                m[k] = [x - m[k][i] * y for x, y in zip(m[k], m[i], strict=True)]
    if any(any(row[n:]) for row in m[n:]):
        return None
    if any(not any(row[n:]) for row in m[:n]):
        return None
    return {key: tuple(m[i][n + j] for i in range(n)) for j, key in enumerate(rows)}


def synthesize(spec, rows):
    radius = spec.get("radius", 1)
    basis = modes(radius)
    if "modes" in spec:
        v = spec["modes"]
        check(isinstance(v, list) and 1 <= len(v) <= 3)
        check(
            all(
                isinstance(p, list)
                and len(p) == 2
                and all(type(i) is int for i in p)
                and tuple(p) in basis
                for p in v
            )
        )
        w = tuple(map(tuple, v))
        c = fit(w, rows)
        check(c is not None, "Направления зависимы, лишние или не дают требуемых гессианов")
        return w, c, {"specified": True}
    visited = 0
    for width in range(1, 4):
        found = []
        for weights in combinations(basis, width):
            visited += 1
            c = fit(weights, rows)
            if c is not None:
                found.append((weights, c))
        if found:
            w, c = min(found, key=lambda item: (sum(x * x + y * y for x, y in item[0]), item[0]))
            return (
                w,
                c,
                {"specified": False, "tried": visited, "at_minimum": len(found), "radius": radius},
            )
    raise ValueError("Библиотека не содержит разложения")


def chart(weights):
    """Choose the periods of the matter functions as the angular coordinates.

    The two rows of the basis act on the original pair of fields. Retain
    every integral harmonic, including dependencies between three modes.
    """
    if len(weights) == 1:
        a, b = weights[0]
        return (weights[0], (-b, a)), ((1, 0),)
    if len(weights) == 2:
        return weights, ((1, 0), (0, 1))
    from sympy import Matrix
    from sympy.matrices.normalforms import hermite_normal_form

    w = Matrix(weights)
    f = hermite_normal_form(w.T).T
    r = w * f.inv()
    check(all(v.is_Integer for v in r))
    return tuple(tuple(map(int, row)) for row in f.tolist()), tuple(
        tuple(map(int, row)) for row in r.tolist()
    )


def build(spec):
    rows, model = tensors(spec)
    w, c, search = synthesize(spec, rows)
    frame, modes = chart(w)
    for (a, b), (x, y) in zip(w, modes, strict=True):
        check(tuple(x * t + y * s for t, s in zip(*frame, strict=True)) == (a, b))
    out = {
        "targets": {k: list(map(str, row)) for k, row in rows.items()},
        "modes": list(map(list, w)),
        "coefficients": {k: list(map(str, row)) for k, row in c.items()},
        "frame": list(map(list, frame)),
        "harmonics": list(map(list, modes)),
        "search": search,
    }
    if model is not None:
        out["profile"] = model
    return modes, out
