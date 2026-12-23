"""Generate two static patches and paired odd-parity master fields."""

from copy import deepcopy

import sympy as sp

from .bridge_models import num
from .duality_family import (
    B,
    L,
    N,
    factor,
    geometry,
    lam,
    mu,
    q,
    r,
    recover,
    s,
    speed,
    t,
    x,
    z,
)
from .duality_maps import Operator, check, poly, search, show


def exact(value):
    return sp.factor(sp.radsimp(sp.cancel(value)))


def patch(charge, shift, minimum):
    maximum = minimum / (3 * minimum - 1)
    low = exact(minimum**2 * (1 - minimum) / 2)
    high = exact(maximum**2 * (1 - maximum) / 2)
    check(
        0 < maximum < minimum and shift > 0 and low < shift < high,
        "Нет открытой статической области",
    )
    return {
        "well": str(minimum),
        "peak": str(maximum),
        "well_height": str(low),
        "peak_height": str(high),
        "lambda": str(shift),
        "charge_squared": str(charge),
    }


def mode(level, angle, charge, shift, branch, minimum):
    law = recover()[0]["selected"]
    check(sp.simplify(branch * (branch - law["h"]) - law["g"] * charge * (level - law["b"])) == 0)
    tag = "E" if branch <= 0 else "G"
    check(tag == "E" or angle >= 2)
    report = patch(charge, shift, minimum)
    report.update(ell=angle, level=level, branch=tag, eigenvalue=str(branch))
    return report


def instance(i, j, k, position):
    geo = geometry()
    law, _, target, source = recover()
    values = {L: i * (i + 1), N: j * (j + 1), t: k}
    aa, bb, qq, rr = [exact(geo[key].subs(t, k)) for key in (s, B, q, r)]
    scale = exact(1 / (aa * k))
    v = exact(target.subs(values))
    u = exact(source.subs({z: v, t: k}))
    d = exact(-bb / aa)
    peak = exact(d / (3 * d - 1))
    lo = max(sp.S.Zero, exact(d**2 * (1 - d) / 2))
    hi = exact(peak**2 * (1 - peak) / 2)
    left = exact(lo + (hi - lo) * position)
    right = exact(geo[mu].subs({lam: left, t: k}))
    m1 = mode(values[L], i, qq, left, u, d)
    m2 = mode(values[N], j, rr, right, v, bb)
    check(m1["branch"] != m2["branch"] and aa < 0 and scale < 0)
    p1, p2 = speed(qq, left), speed(rr, right)
    coef = law["selected"]["c"]
    w1, w2 = factor(qq, values[L], u, coef), factor(rr, values[N], v, coef)
    f = aa * x + bb
    check(sp.expand(aa * p1 - scale * p2.subs(x, f)) == 0)
    check(sp.expand(k * w1 - w2.subs(x, f)) == 0)
    row = {
        "source": m1,
        "target": m2,
        "t": str(k),
        "slope": str(aa),
        "offset": str(bb),
        "signed_scale": str(scale),
        "frequency_ratio": str(-scale),
    }
    if k.is_Rational:
        first = Operator(poly(p1), poly(p1 * w1))
        second = Operator(poly(p2), poly(p2 * w2))
        blind = search(first, second)
        check(blind["scope"] == "smooth_local" and len(blind["maps"]) == 1)
        check(blind["maps"][0]["a"] == str(aa) and blind["maps"][0]["scale"] == str(scale))
        row["blind"] = blind
    return row


def pairs(angles, position):
    i, j = angles
    _, levels, _, _ = recover()
    quadratic = poly(levels.subs({L: i * (i + 1), N: j * (j + 1)}), t)
    roots = sp.solve(quadratic.as_expr(), t)
    return [instance(i, j, exact(k), position) for k in roots if k > 0]


def background(model):
    """Validate the electrovac seed used to normalize the master equations."""
    from .curved import experiment

    run = experiment(model)
    check(run.report["status"] == "SYMBOLIC" and run.system is not None)
    system = run.system
    check(tuple(map(str, system.axes)) == ("v", "r", "z", "p"))
    mass, electric, magnetic, cosmo = sp.symbols("M Q P L")
    _, radius, costheta, _ = system.axes
    check(
        system.curvature == 1
        and system.gauge == 1
        and system.energy == cosmo
        and system.scalar == 0
    )
    check(
        all(
            sp.cancel(a - b) == 0
            for a, b in zip(
                system.potential, (-electric / radius, 0, 0, magnetic * costheta), strict=True
            )
        )
    )
    check(system.metric.matrix[0, 1] == 1)
    diag = sp.diag(0, 0, radius**2 / (1 - costheta**2), radius**2 * (1 - costheta**2))
    diag[0, 0] = system.metric.matrix[0, 0]
    diag[0, 1] = diag[1, 0] = 1
    check(all(sp.cancel(v) == 0 for v in system.metric.matrix - diag))
    effective = sp.cancel(-(x**2) * diag[0, 0].subs(radius, mass / x))
    charge = (magnetic**2 + electric**2) / (2 * mass**2)
    shift = cosmo * mass**2 / 3
    check(
        sp.cancel(effective - speed(charge, shift)) == 0,
        "Нужна геометрия Рейснера — Нордстрёма с Λ",
    )
    return {
        "speed": show(effective),
        "q": show(charge),
        "lambda": show(shift),
        "components": run.report["checked_components"],
        "perturbations": "external axial master ansatz",
    }


def family(spec):
    check({"pairs"} <= set(spec) <= {"pairs", "position", "background"})
    pos = sp.Rational(num(spec.get("position", "1/2")))
    check(0 < pos < 1)
    raw = spec["pairs"]
    check(isinstance(raw, list) and 1 <= len(raw) <= 36)
    models = {}
    for angles in raw:
        check(
            isinstance(angles, list)
            and len(angles) == 2
            and all(type(v) is int and 1 <= v <= 500 for v in angles)
        )
        key = "_".join(map(str, angles))
        check(key not in models)
        models[key] = pairs(angles, pos)
    out = {
        "recovery": deepcopy(recover()[0]),
        "pairs": models,
        "count": sum(map(len, models.values())),
        "rational": sum("blind" in row for group in models.values() for row in group),
    }
    if "background" in spec:
        out["geometry"] = background(spec["background"])
    return out
