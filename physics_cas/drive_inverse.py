"""Remove an unknown shared waveform and synthesize actions with one hidden field."""

from fractions import Fraction as Q
from math import isqrt

import sympy as sp

from .drive_fit import fit, groups, old, response
from .drive_models import Action, check, encode

Z = sp.Symbol("z")


def align(p):
    delays = [next(i for i, v in enumerate(f) if v) for f in p.filters]
    n = p.samples - max(delays)
    check(n > 0, "Задержка превышает длительность записи")
    return n, delays


def unfilter(p, d):
    length, delays = align(p)
    result = []
    for j, delay in enumerate(delays):
        y = p.data[d.label][j :: p.size]
        if any(y[:delay]):
            return None
        f = p.filters[j][delay:]
        row = []
        for t in range(length):
            correction = sum(w * row[t - i] for i, w in enumerate(f[1 : t + 1], 1))
            row.append((y[t + delay] - correction) / f[0])
        result.append(row)
    return [sp.Matrix(v) for v in zip(*result, strict=True)]


def primitive(y):
    # B=Y^{-1} as a truncated matrix series. Seek the lowest degree F=qB,
    # with q scalar and F(0)=I. This only uses consecutive measured coefficients.
    n = len(y)
    m = y[0].rows
    I = sp.eye(m)
    zero = sp.zeros(m)
    scale = y[0][0, 0]
    if not scale or y[0] != scale * I:
        return {"status": "uncalibrated"}, None
    inv = [I / scale]
    for k in range(1, n):
        inv.append(-sum((y[i] * inv[k - i] for i in range(1, k + 1)), zero) / scale)
    for degree in range(min(n, 5)):
        if n == degree + 1:
            return {"status": "short"}, None
        rows = []
        for k in range(degree + 1, n):
            block = [inv[k - i] if i <= k else zero for i in range(1, n)]
            rows.extend([[r[j] for r in block] + [-scale * inv[k][j]] for j in range(m * m)])
        mat, pivots = sp.Matrix(rows).rref()
        if n - 1 in pivots:
            continue
        if len(pivots) < n - 1:
            return {"status": "ambiguous", "degree": degree}, None
        q = [scale, *mat[: n - 1, -1]]
        F = [sum((q[i] * inv[k - i] for i in range(k + 1)), zero) for k in range(degree + 1)]
        for k in range(n):
            check(sum((F[i] * y[k - i] for i in range(min(k, degree) + 1)), zero) == q[k] * I)
        return {
            "status": "unique",
            "degree": degree,
            "inverse": [encode(r) for r in F],
            "scalar": list(map(str, q)),
        }, F
    return {"status": "above_limit"}, None


def rational_action(a, c, gram, beta, label):
    # gram = v v^T. Keep a rational mass if normalization needs a square root.
    n = a.rows
    j = next(i for i in range(n) if gram[i, i] > 0)
    u = gram[j, j]
    root = sp.Rational(isqrt(int(u.p)), isqrt(int(u.q)))
    if root**2 == u:
        v = gram[:, j] / root
        mass = sp.Integer(1)
    else:
        v = gram[:, j]
        mass = u
    check(v * v.T / mass == gram)
    s = a.row_join(v).col_join(v.T.row_join(sp.Matrix([[mass * c]])))
    return Action(
        label, sp.diag(*([1] * n + [mass])), s, sp.eye(n).row_join(sp.zeros(n, 1)), Q(beta)
    )


def synthesize(F):
    m = F[0].rows
    I = sp.eye(m)
    if any(r != r.T for r in F):
        return {"reason": "asymmetric"}, []
    if len(F) == 3 and (beta := F[2][0, 0]) > 0 and F[2] == beta * I:
        return {"reason": "visible"}, [Action("visible", I, -F[1], I, Q(beta))]
    if len(F) != 5 or F[4][0, 0] <= 0:
        return {"reason": "degree"}, []
    beta = sp.sqrt(F[4][0, 0])
    if not beta.is_Rational or F[4] != beta**2 * I or F[3] != beta * F[1]:
        return {"reason": "lag"}, []
    # For a normalized reciprocal action in a visible/hidden orthogonal basis:
    # F=(I-Az+beta z²)(1-cz+beta z²)-z² vv^T.
    A = -F[1] - Z * I
    R = 2 * beta * I + Z * A - F[2]
    # Any principal 2x2 minor supplies a monic quartic; check all entries at roots.
    poly = sp.Poly(R[:2, :2].det(), Z)
    roots = sorted(poly.ground_roots())
    remainder = int(poly.count_roots(-sp.oo, sp.oo)) - len(roots)
    decisions = []
    candidates = []
    for root in roots:
        gram = R.subs(Z, root)
        ok = gram.rank() == 1 and gram.trace() > 0
        decisions.append({"hidden": str(root), "gram": encode(gram), "positive_rank_one": bool(ok)})
        if ok:
            candidates.append(
                rational_action(A.subs(Z, root), root, gram, beta, f"hidden{len(candidates) + 1}")
            )
    check(remainder >= 0)
    return {
        "reason": "quartic",
        "polynomial": list(map(str, poly.all_coeffs())),
        "other_real_roots": remainder,
        "roots": decisions,
    }, candidates


def reconstruct(p, ds, saved):
    runs = [d for d in ds if d.direction]
    v = sp.Matrix([d.direction for d in runs]).T
    basis = v.rref()[1]
    if len(basis) < p.size:
        return {"status": "directions"}
    V = v[:, basis]
    samples = [unfilter(p, d) for d in runs]
    if any(r is None for r in samples):
        return {"status": "delay"}
    y = []
    for row in zip(*samples, strict=True):
        M = sp.Matrix.hstack(*row)
        h = M[:, basis] * V.inv()
        if h * v != M:
            return {"status": "inconsistent"}
        y.append(h)
    result, F = primitive(y)
    if F is not None:
        extra, candidates = synthesize(F)
        result["synthesis"] = extra
        result["actions"] = []
        for j, m in enumerate(candidates):
            blocks = {m.name: {d.label: response(p, m.moments(p.samples), d) for d in p.devices}}
            info = fit(p, blocks, m.name, old(saved, "actions", j, "fit"))
            result["actions"].append({"model": m.input(), "fit": info})
    return result


def recover(p, saved):
    by_group = groups([d for d in p.devices if d.label in p.data and d.direction])
    return {g: reconstruct(p, ds, old(saved, g)) for g, ds in by_group.items()}
