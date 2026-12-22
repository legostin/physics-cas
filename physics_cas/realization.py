"""Exact finite response realization from signed matrix-valued moments."""

from dataclasses import dataclass

import sympy as sp

from .responses import primitive
from .synthesis import vector


def matrix(a):
    return [vector(row) for row in a.tolist()]


@dataclass(frozen=True)
class Sample:
    z: sp.Rational
    center: sp.Matrix
    error: sp.Matrix


def inertia(a):
    """Yield orthogonal non-null directions for a symmetric form, including 2x2 pivots."""
    x = sp.eye(a.rows)
    while x.cols:
        g = x.T * a * x
        j = max(range(g.rows), key=lambda i: abs(g[i, i]))
        if not g[j, j]:
            pair = next(((i, k) for i in range(g.rows) for k in range(i) if g[i, k]), None)
            if pair is None:
                return
            j, k = pair
            x[:, j] += x[:, k]
        u = x[:, j]
        d = u.dot(a * u)
        yield u, d
        x.col_del(j)
        x = x - u * (u.T * a * x) / d


def fields(poles):
    """One realization per residue. Couplings are sqrt(strength) times a primitive axis."""
    for mass2, residue in sorted(poles.items()):
        for u, d in inertia(residue):
            c = residue * u
            axis = primitive(c)
            i = next(i for i, x in enumerate(axis) if x)
            yield {
                "mass_squared": str(mass2),
                "sign": int(sp.sign(d)),
                "axis": list(axis),
                "strength": str((c[i] / axis[i]) ** 2 / abs(d)),
            }


def residues(modes):
    """Group the vertices of a generated static action by mass for forward solvers."""
    result = {}
    for mode in modes:
        mu = sp.Rational(mode["mass_squared"])
        x = sp.Matrix(mode["axis"])
        result[mu] = (
            result.get(mu, sp.zeros(x.rows))
            + mode["sign"] * sp.Rational(mode["strength"]) * x * x.T
        )
    return result


def moments(samples, degree):
    """Barycentric map annihilating the contact polynomial, for each channel pair."""
    n = len(samples)
    weights = [1 / sp.prod(t.z - s.z for t in samples if t != s) for s in samples]
    out = []
    for k in range(n - degree - 1):
        a = sp.zeros(samples[0].center.rows)
        e = a.copy()
        for w, s in zip(weights, samples, strict=True):
            v = w * (-s.z) ** k
            a += v * s.center
            e += abs(v) * s.error
        out.append((a, e))
    return weights, out


def hankel(seq, depth, shift=0):
    return sp.Matrix.vstack(
        *(sp.Matrix.hstack(*(seq[i + j + shift] for j in range(depth))) for i in range(depth))
    )


def _robust(a, e, basis, sign):
    """Find a subspace where even the comparison matrix is strictly positive."""
    keep = []
    for u, d in basis:
        if sign * d <= 0:
            continue
        x = sp.Matrix.hstack(*keep, u)
        bound = x.applyfunc(abs)
        g = sign * x.T * a * x - bound.T * e * bound
        # Previous block is positive definite, so only one more minor is needed.
        if g.det() > 0:
            keep.append(u)
    return [vector(u) for u in keep]


def bounds(seq):
    """Independent lower bounds for both signs, valid for every point in the bands."""
    centers, errors = zip(*seq, strict=True)
    proofs = []
    lower = [0, 0]
    for shift in range(min(2, len(seq))):
        r = (len(seq) + 1 - shift) // 2
        a = hankel(centers, r, shift)
        e = hankel(errors, r, shift)
        basis = list(inertia(a))
        pos, neg = (_robust(a, e, basis, sign) for sign in (1, -1))
        lower = [max(lower[0], len(pos)), max(lower[1], len(neg))]
        proofs.append({"shift": shift, "depth": r, "positive": pos, "negative": neg})

    # A stricter one-channel test. If L(z^j) keeps its sign then L is
    # strict on every nonzero polynomial with nonnegative coefficients.
    strict = []
    for i in range(centers[0].rows):
        for sign in (1, -1):
            margins = [sign * (-1) ** k * a[i, i] - e[i, i] for k, (a, e) in enumerate(seq)]
            m = next((j for j, v in enumerate(margins) if v <= 0), len(margins))
            if m:
                strict.append({"channel": i, "sign": sign, "margins": vector(margins[:m])})
                j = int(sign < 0)
                lower[j] = max(lower[j], (m + 1) // 2)
                lower[1 - j] = max(lower[1 - j], m // 2)
    distinct = max((len(s["margins"]) for s in strict), default=0)
    return {
        "positive": lower[0],
        "negative": lower[1],
        "distinct_poles": distinct,
        "subspaces": proofs,
        "monomials": strict,
    }


def pencil(samples, seq):
    """Recover all residues at equality in the rank bound, without a mass grid."""
    r = len(seq) // 2
    a = hankel([v for v, _ in seq], r)
    b = hankel([v for v, _ in seq], r, 1)
    pivots = a.rref()[1]
    info = {"depth": r, "pivots": list(pivots)}
    k = len(pivots)
    if not k:
        return {}, info
    inv = a.extract(pivots, pivots).inv()
    t = inv * b.extract(pivots, pivots)
    poly = t.charpoly().as_poly()
    info["characteristic"] = vector(poly.all_coeffs())
    roots = poly.ground_roots()
    if sum(roots.values()) != k:
        return None, dict(info, issue="NON_RATIONAL_SPECTRUM")
    if min(roots) < 0:
        return None, dict(info, issue="NEGATIVE_MASS_SQUARED")
    left = a.extract(range(samples[0].center.rows), pivots)
    poles = {}
    for mu in roots:
        projector = sp.eye(k)
        for other in roots:
            if mu != other:
                projector = projector * (t - other * sp.eye(k)) / (mu - other)
        if (t - mu * sp.eye(k)) * projector != sp.zeros(k):
            return None, dict(info, issue="DEFECTIVE_PENCIL")
        scale = sp.prod(s.z + mu for s in samples)
        poles[mu] = scale * left * projector * inv * left.T
    return poles, info


def kernel(z, poles, contact, q):
    out = sp.zeros(q)
    for mu, residue in poles.items():
        out += residue / (z + mu)
    for k, coefficient in enumerate(contact):
        out += coefficient * z**k
    return out


def _combine(weights, values):
    return sum((c * v for c, v in zip(weights, values, strict=True)), sp.zeros(values[0].rows))


def recover(samples, degree, seq):
    q = samples[0].center.rows
    poles, info = pencil(samples, seq)
    words = [[s.z**k for k in range(degree + 1)] for s in samples]
    if poles is not None:
        contact = []
        if degree >= 0:
            residual = [s.center - kernel(s.z, poles, [], q) for s in samples[: degree + 1]]
            inv = sp.Matrix(words[: degree + 1]).inv()
            contact = [_combine(row, residual) for row in inv.tolist()]
        if all(kernel(s.z, poles, contact, q) == s.center for s in samples):
            return poles, contact, info, "PENCIL"
        info["issue"] = "INCONSISTENT_RECONSTRUCTION"

    # A constructive upper bound for arbitrary samples, even when the
    # minimal pencil fails. The chosen poles are interpolation nodes only.
    m = len(seq)
    design = sp.Matrix(
        [[1 / (s.z + j) for j in range(m)] + w for s, w in zip(samples, words, strict=True)]
    )
    coeff = [_combine(row, [s.center for s in samples]) for row in design.inv().tolist()]
    poles = {sp.Integer(i): a for i, a in enumerate(coeff[:m]) if not a.is_zero_matrix}
    return poles, coeff[m:], info, "INTERPOLATION"


def realize(samples, degree):
    weights, seq = moments(samples, degree)
    lower = bounds(seq)
    poles, contact, info, origin = recover(samples, degree, seq)
    modes = list(fields(poles))
    upper = [sum(m["sign"] == s for m in modes) for s in (1, -1)]
    exact = all(s.error.is_zero_matrix for s in samples)
    minimal = upper == [lower["positive"], lower["negative"]]
    identified = (
        exact
        and minimal
        and (
            (origin == "PENCIL" and len(modes) == len(info["pivots"]))
            or len(samples) > len(modes) + len(poles) + degree
        )
    )
    if (
        lower["positive"] > upper[0]
        or lower["negative"] > upper[1]
        or lower["distinct_poles"] > len(poles)
    ):
        raise ArithmeticError("Несогласованные оценки числа полей")
    # Reassemble the actual exported action, including all degenerate fields.
    check = residues(modes)
    if any(check.get(mu, sp.zeros(a.rows)) != a for mu, a in poles.items()) or any(
        kernel(s.z, check, contact, s.center.rows) != s.center for s in samples
    ):
        raise ArithmeticError("Действие не воспроизводит отклики")
    return (
        {
            "status": "MINIMAL" if minimal else "BOUNDED",
            "minimal_kernel_identified": bool(identified),
            "exact_input": exact,
            "weights": vector(weights),
            "moments": [{"center": matrix(a), "error": matrix(e)} for a, e in seq],
            "lower": lower,
            "pencil": info,
            "action": {
                "origin": origin,
                "fields": modes,
                "contact": list(map(matrix, contact)),
                "positive": upper[0],
                "negative": upper[1],
            },
        },
        check,
        contact,
    )
