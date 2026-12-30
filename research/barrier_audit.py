"""Alternative sums, direct stationary folds, and checks against published data."""

from functools import partial
from math import exp, isclose, log

import numpy as np

from physics_cas import barrier_model as model
from physics_cas.barrier_paths import Branch, build, fmt, pack
from physics_cas.stationary import magnitude, require
from physics_cas.stationary_work import work

from .barrier_direct import direct, stencil
from .barrier_precision import high_precision

# gbdl/ds-frontier, VolumeBarrier/{expected,merger-output}.txt
DATA = {
    1450: (2.35627676, 3.69124085),
    2200: (2.35658804, 3.69167989),
}


def close(a, b, tol=5e-8):
    require(isclose(float(a), float(b), rel_tol=tol, abs_tol=0), f"Не согласуются {a} и {b}")


def lattice(cut):
    r = Branch(partial(model.pieces, winding=direct, cut=cut))
    v = exp(r.s.coordinate - r.m.coordinate)
    height = r.height / r.energy
    axes = r.axes
    for a, b in zip(axes, DATA[cut], strict=True):
        close(a, b, 4e-9)
    mixed = r.collision(0.5, 5)
    out = {
        "limit": cut,
        "representatives": len(stencil(cut)),
        "volume": fmt(v, 10),
        "relative": fmt(height, 10),
        "axes": pack(axes * model.SCALES),
        "equal_mix": fmt(mixed.t),
    }
    if cut == 2200:
        close(v, 2.194495325119293, 1e-9)
        close(height, 1.0154726473558047, 1e-10)
        linear = (r.s.terms[1].value - r.m.terms[1].value) / r.height / 1.0e4
        close(linear, -4.6858610820589616e-5, 1.0e-9)
        m, s = [r.family.at(t.y, [0.0, 1.0e-4], i) for i, t in enumerate((r.m, r.s))]
        change = (s.energy.value - m.energy.value) / r.height - 1
        close(change, -4.685805646154062e-5, 1.0e-6)
        out.update(wall_linear=fmt(linear), wall_unit=fmt(change, 6))
    return out


def simultaneous(r, share):
    """21 equations. Unknowns are 10 fields, the null vector, and the dose.

    This solve does not use the relaxed curvature as a scalar root or trace
    the graph over log volume. Start between the two individual collisions.
    """
    direction = r.direction(share)
    a, b = (t.point for t in r.ends)
    initial = (1 - share) * np.r_[a.y, a.tangent] + share * np.r_[b.y, b.tangent]
    x = np.append(initial, 1.0)

    def system(z):
        y, h, t = z[:10], z[10:20], z[-1]
        e = r.family.energy(r.family.evaluate(y), t * direction)
        return np.r_[e.grad, e.hess @ h, model.VOLUME @ h - 1]

    for _ in range(8):
        error = system(x)
        if magnitude(error) < 1e-12:
            break
        eps = 1e-5
        jac = np.column_stack(
            [(system(x + d) - system(x - d)) / (2 * eps) for d in np.eye(len(x)) * eps]
        )
        x -= np.linalg.solve(jac, error)
    require(magnitude(system(x)) < 1e-11, "Ошибка системы с нулевым вектором")
    return x


def checked_mixture(r, w):
    f = r.collision(w, 11)
    other = simultaneous(r, w)
    close(f.t, other[-1], 3e-9)
    require(magnitude(f.point.y - other[:10]) < 1e-8, "Расходятся координаты")
    h = 1.0e-4
    dd = r.axes * np.array([-1.0, 1.0])
    d2, shift = r.family.bend(f, r.direction(w), dd)
    u, v = (r.collision(w + z * h, 5) for z in (1, -1))
    close((u.derivative(dd) - v.derivative(dd)) / (2 * h), d2, 2.0e-5)
    close((u.point.coordinate - v.point.coordinate) / (2 * h), shift, 2.0e-5)
    return {
        "share": fmt(w),
        "threshold": fmt(f.t),
        "augmented": fmt(other[-1]),
        "bend": fmt(d2, 6),
        "null_error_below": "1e-11",
    }


def independently(r):
    out = []
    for a, b in ((0.49, 0), (0, 0.49), (0.49, 0.49), (0.495, 0), (0, 0.495)):
        d = r.axes * np.array([a, b])
        m, s = [r.family.at(t.y, d, i) for i, t in enumerate((r.m, r.s))]
        height = (s.energy.value - m.energy.value) / r.height
        require(s.coordinate > m.coordinate and height > 0, "Не найдена исходная пара")
        out.append({"bulk_share": fmt(a), "wall_share": fmt(b), "relative": fmt(height, 7)})
    return out


def asymptotic(r):
    f = r.collision(0.5, 16)
    times = [0.99, 0.999, 0.9999]
    stat = []
    for t in times:
        m, s = [r.family.at(z.y, t * f.point.controls, i) for i, z in enumerate((r.m, r.s))]
        stat.append(((s.energy.value - m.energy.value) / r.height, s.coordinate - m.coordinate))
    gap = log(stat[1][0] / stat[2][0]) / log(10)
    spacing = log(stat[1][1] / stat[2][1]) / log(10)
    close(gap, 1.5, 0.001)
    close(spacing, 0.5, 0.001)
    pred = f.normal_form * f.t**1.5 / r.height
    close(stat[-1][0] / 1e-6, pred, 0.0002)
    return {
        "height_power": fmt(gap, 5),
        "spacing_power": fmt(spacing, 5),
        "prediction": fmt(pred, 7),
    }


def audit(results):
    runs = [lattice(k) for k in DATA]
    r = build(64)
    precise = high_precision()
    close(precise["barrier"], r.height, 5e-10)
    for name in ("bulk", "wall", "mixed"):
        field = "relative_" + ("interaction" if name == "mixed" else name)
        close(precise[field], results["unit"]["response"][name], 2e-7)
    w = Branch(partial(model.pieces, order=80, span=7.0, wide=True))
    close(r.height / r.energy, 1.01551010, 8e-9)
    require(1.01548968 < r.height / r.energy < 1.01552693, "Вне интервала авторов")
    for a, b in zip(r.axes, w.axes, strict=True):
        close(a, b, 1.0e-9)
    p = r.collision(0.5, 20)
    q = w.collision(0.5, 24)
    close(p.t, q.t, 1.0e-9)
    close(p.t, runs[-1]["equal_mix"], 3e-7)

    # A larger parameter rectangle where ordinary four-corner subtraction is safe.
    def gap(a, b):
        lo, hi = [r.family.at(z.y, [a, b], i) for i, z in enumerate((r.m, r.s))]
        return (hi.energy.value - lo.energy.value) / r.height

    four = gap(0.01, 0.025) - gap(0.01, 0) - gap(0, 0.025) + 1
    check = work(r.family, r.m, r.s, [0.01, 0.025], 5)[2] / r.height
    close(check, four, 1e-6)
    close(check, results["percent"]["response"]["mixed"], 1.0e-6)
    return {
        "finite": runs,
        "unit_work": precise,
        "quadrature": {
            "order": 80,
            "span": 7,
            "expanded": True,
            "axes": pack(w.axes * model.SCALES),
            "relative": fmt(w.height / w.energy, 10),
            "equal_mix": fmt(q.t),
        },
        "fold_checks": [checked_mixture(r, x) for x in (0.15, 0.5, 0.51373848, 0.85)],
        "separate": independently(r),
        "scaling": asymptotic(r),
        "rectangle": {"direct": fmt(four, 6), "integrated": fmt(check, 6)},
    }
