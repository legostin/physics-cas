"""Recover real contact polynomials from summed intensities on an exact finite grid."""

from fractions import Fraction as Q

import sympy as sp

from .bridge_models import num
from .intensity_laws import (
    T,
    Z,
    check,
    columns,
    dump,
    law,
    poly,
    requirements,
    settings,
    total,
)


def grid(h, d, m):
    """A lower set for (normalized spectrum - minimal spectrum) / z."""
    bound = 2 * (d + h)
    for j in range(bound + 1):
        t = -1 / (m + 2 + j)
        yield t, [Q(i + 1) for i in range((bound - j) // 2 + 1)]


def sample(h, d, m, coeff):
    p = total(h, m, coeff)
    result = []
    for t, energies in grid(h, d, m):
        row = p.eval(T, t)
        values = []
        for s in energies:
            z = -s * (s + t)
            values.append(str(Q(row.eval(z)) / (z * t ** (h - 1)) ** 2))
        result.append(values)
    return result


def interpolate(h, d, m, raw):
    """Newton interpolation in z on each line after subtracting previous t layers."""
    check(isinstance(raw, list) and len(raw) == 2 * (d + h) + 1)
    base = total(h, m, {})
    result, scale = poly(0), poly(1)
    for (t, energies), values in zip(grid(h, d, m), raw, strict=True):
        check(isinstance(values, list) and len(values) == len(energies))
        known = (base + poly(Z) * result).eval(T, t)
        denom = Q(scale.eval(T, t).LC())
        nodes = []
        diffs = []
        for s, y in zip(energies, values, strict=True):
            z = -s * (s + t)
            nodes.append(z)
            rhs = num(y) * (z * t ** (h - 1)) ** 2
            diffs.append((rhs - Q(known.eval(z))) / (z * denom))
        for k in range(1, len(nodes)):
            for j in reversed(range(k, len(nodes))):
                diffs[j] = (diffs[j] - diffs[j - 1]) / (nodes[j] - nodes[j - k])
        layer = poly(0)
        for z, c in reversed(list(zip(nodes, diffs, strict=True))):
            layer = layer * poly(Z - z) + poly(c)
        result += scale * layer
        scale *= poly(T - t)
    return base + poly(Z) * result


def spectrum(raw, h, d):
    check(isinstance(raw, list) and len(raw) <= 2048)
    terms = {}
    for row in raw:
        check(isinstance(row, list) and len(row) == 3)
        a, b, v = row
        check(type(a) is int and type(b) is int and min(a, b) >= 0 and a + 2 * b <= 2 * (d + h + 1))
        check((a, b) not in terms and num(v))
        terms[a, b] = num(v)
    return poly(terms)


def recover(spec):
    mode = "grid" if "grid" in spec else "spectra"
    check(set(spec) == {"spin", "degree", "masses2", mode})
    h, d, masses = settings(spec)
    width = requirements(h, d)["series"]
    data = spec[mode]
    check(
        isinstance(data, list) and len(data) == len(masses) and len(masses) >= width,
        f"Для обращения нужно не менее {width} различных масс и данные для каждой",
    )
    target = [
        interpolate(h, d, m, raw) if mode == "grid" else spectrum(raw, h, d)
        for m, raw in zip(masses, data, strict=True)
    ]
    # The leading z slice is linear, with two copies of the highest power of mass.
    matrix = sp.Matrix(
        [
            [
                2 * (-1) ** (h - 1) * (-m) ** (h + i) * 2 ** (h - i) * (2 if i == h else 1)
                for i in range(width)
            ]
            for m in masses[:width]
        ]
    )
    inverse = matrix.inv()
    out = {"determinant": str(matrix.det()), "layers": []}
    allowed = {key for _, key in columns(h, d)}
    result = {}
    for b in range((d - h) // 2 + 1):
        residual = [
            (p - total(h, m, result)).as_dict() for p, m in zip(target, masses, strict=True)
        ]
        # Each t monomial has an independent right hand side.
        for a in sorted({k for _, k, j in allowed if j == b}):
            rhs = sp.Matrix([r.get((a + 3 * h - 1, b + 1), 0) for r in residual[:width]])
            for i, c in enumerate(inverse * rhs):
                if c and (i, a, b) in allowed:
                    result[i, a, b] = Q(c)
        out["layers"].append({"z": b, "nonzero": sum(j == b for _, _, j in result)})
        # Reject inconsistent low slices immediately, including redundant masses.
        last = b == (d - h) // 2
        for m, p in zip(masses, target, strict=True):
            diff = (p - total(h, m, result)).as_dict()
            if diff:
                a0, b0 = min(diff, key=lambda x: (x[1], x[0]))
                if last or b0 <= b + 1:
                    return out | {
                        "status": "conflict",
                        "residual": {"mass2": str(m), "term": [a0, b0, str(diff[a0, b0])]},
                    }
    return out | {"status": "recovered", "law": dump(result)}


def experiment(parent, data):
    check(set(data) == {"branch", "masses2", "mode"} and data["mode"] in ("spectra", "grid"))
    name = data["branch"]
    check(name in ("left", "right") and parent["status"] == "ambiguous")
    spec = {key: parent["input"][key] for key in ("spin", "degree")}
    spec["masses2"] = data["masses2"]
    h, d, masses = settings(spec)
    coeff = law(h, d, parent["branches"][name])
    mode = data["mode"]
    spec[mode] = [
        sample(h, d, m, coeff) if mode == "grid" else dump(total(h, m, coeff).as_dict())
        for m in masses
    ]
    return spec


def factor(parent):
    from . import amplitude
    from .amplitude_search import S, U
    from .amplitude_search import T as transfer

    h, d, masses = settings(parent["input"])
    check(parent["status"] == "recovered" and h == 2)
    coeff = law(h, d, parent["law"])
    terms = {"pole": str(coeff.pop((0, -1, 0), 0))}
    for j, label in enumerate(("FF", "FK", "KK")):
        terms[label] = str(
            sum(
                sp.Rational(v) * transfer**a * (S * U) ** b
                for (i, a, b), v in coeff.items()
                if i == j
            )
        )
    return amplitude.study({"gravity": terms, "masses2": list(map(str, masses))})
