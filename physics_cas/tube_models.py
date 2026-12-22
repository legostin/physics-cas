"""Inverse Einstein–Maxwell–scalar construction in a compact radial chart."""

from fractions import Fraction as Q
from math import prod

import sympy as sp

from . import shape_fit
from .bridge_models import num
from .enclose_family import Band
from .rational_box import Ratio

Y, PHI, B, CHARGE = sp.symbols("y phi b q")
T = Y * (1 - Y)
SECTORS = ("magnetic", "electric")


def check(ok, msg="Проверьте данные цилиндрической модели tube"):
    if not ok:
        raise ValueError(msg)


def interval(raw):
    pair = raw if isinstance(raw, list) else [raw, raw]
    check(len(pair) == 2)
    r = Band(*map(num, pair))
    check(0 < r.lo <= r.hi)
    return r


def compile_rows(data, degree):
    """Measure the lapse U, kinetic coupling K or (axis amplitude, radius)
    at a known value of the scalar. D0 is the radial scale constant.
    """
    rows = []
    one = (Q(1),) + (Q(0),) * degree
    for record in data:
        check(isinstance(record, list) and len(record) in (3, 4))
        kind, value, *args = record
        y = num(value)
        check(0 <= y < 1)
        f = tuple(y**j for j in range(degree + 1))
        if kind == "radius":
            check(len(args) == 2 and y > 0)
            scale = (interval(args[0]) * interval(args[1])).square().scale((1 - y) / (8 * y))
            rows.extend(shape_fit.cuts((Q(1), Q(1), *one[2:]), one, scale))
        else:
            check(len(args) == 1 and kind in ("lapse", "kinetic"))
            band = interval(args[0])
            if kind == "lapse":
                rows.extend(shape_fit.cuts(f, one, band.scale(1 - y)))
            else:
                top = (Q(0), Q(0), *(-2 * j * (j - 1) * f[j - 2] for j in range(2, degree + 1)))
                rows.extend(shape_fit.cuts(top, f, band))
    return rows


def profile(coeffs):
    return 1 + sum(c * Y**i for i, c in enumerate(coeffs, 1))


def density(f):
    p = f.diff(Y)
    return sp.expand(f**2 + (1 - 2 * Y) * f * p + T * (f * p.diff(Y) - p**2))


def coefficients(f):
    d = density(f)
    return -2 * f.diff(Y, 2) / f, d.subs(Y, 0) / d, Y + T * f.diff(Y) / f


def action(f):
    kinetic, h, flux = coefficients(f)
    return {
        name: str(sp.factor(expr))
        for name, expr in {
            "f": f,
            "D": density(f),
            "K": kinetic,
            "magnetic": h,
            "electric": 1 / h,
            "flux": flux,
        }.items()
    }


def chart(f, sector):
    """Encode an actual vector potential for the independent curved engine."""
    check(sector in SECTORS)
    scale = CHARGE**2 / (8 * (1 + f.diff(Y).subs(Y, 0)))
    u = f / (1 - Y)
    kinetic, h, flux = coefficients(f)
    gauge = h if sector == "magnetic" else 1 / h
    g = sp.diag(-(u**2), u**2 / (4 * scale * Y * (1 - Y) ** 3), u**2, Y / ((1 - Y) * scale * u**2))

    def write(x):
        return str(sp.factor(x)).replace("**", "^")

    return {
        "coordinates": ["t", "y", "z", "p"],
        "parameters": ["q"] + (["b"] if B in f.free_symbols else []),
        "metric": [[write(x) for x in r] for r in g.tolist()],
        "vector": ["0", "0", "0", write(4 * flux / CHARGE)]
        if sector == "magnetic"
        else ["0", "0", "q*t", "0"],
        "scalar": "y",
        "theory": {"kinetic": write(kinetic.subs(Y, PHI)), "gauge": write(gauge.subs(Y, PHI))},
    }


def laws(box):
    # Remove fixed parameters before Bernstein elevation.
    xs = sp.symbols("a1:" + str(len(box) + 1))
    free = [(x, r) for x, r in zip(xs, box, strict=True) if r.lo != r.hi]
    f = profile([x if r.lo != r.hi else r.lo for x, r in zip(xs, box, strict=True)])
    return f, (Y, *(x for x, _ in free)), tuple(r for _, r in free)


def admissibility(box):
    """Prove positive signs on [0,1] times a real outer box. For a point,
    Sturm also detects an isolated zero or a sign change between sensors.
    """
    f, variables, params = laws(box)
    targets = {"f": f, "minus_second": -f.diff(Y, 2), "D": density(f)}
    if not params:
        bad = [
            k for k, v in targets.items() if v.subs(Y, 0) <= 0 or sp.Poly(v, Y).count_roots(0, 1)
        ]
        if bad:
            return {"status": "excluded", "failed": bad}
    polys = [Ratio.compile(p, 1, variables) for p in targets.values()]
    pieces = []

    def visit(span, depth):
        floors = [p.bounds((span, *params)).lo for p in polys]
        if min(floors) > 0:
            pieces.append(
                {"at": span.show(), "lower": dict(zip(targets, map(str, floors), strict=True))}
            )
            return True
        if not depth:
            return False
        return visit(Band(span.lo, span.mid), depth - 1) and visit(
            Band(span.mid, span.hi), depth - 1
        )

    if visit(Band(Q(0), Q(1)), 6):
        return {"status": "certified", "pieces": pieces}
    return {
        "status": "unresolved" if params else "certified",
        "method": "box too wide" if params else "Sturm",
    }


def reciprocal(r):
    check(r.lo > 0)
    return Band(1 / r.hi, 1 / r.lo)


def forecast(box, q, radius):
    """Transport the same action to another axis amplitude and chart radius."""
    d0 = Band(Q(1), Q(1)) + box[0]
    h2 = (q * radius) ** 2
    y = Band(h2 / (8 * d0.hi + h2), h2 / (8 * d0.lo + h2))
    f, variables, params = laws(box)
    loc = (y, *params)
    d = density(f)
    # Work with w = D/D0, maintaining common coefficients in the ratio.
    w = Ratio.compile(d, d.subs(Y, 0), variables).bounds(loc)
    if not w or w.lo <= 0:
        return None
    u = Ratio.compile(f, 1 - Y, variables).bounds(loc)
    return {
        "scalar": y.show(),
        "lapse": u.show(),
        "electric": w.show(),
        "magnetic": reciprocal(w).show(),
    }


def alternative(f, nodes, target):
    """Preserve jets through order 2 at the training points and order 1
    at a fresh target. Change H at that target while keeping U and flux.
    """
    if target in nodes or not 0 < target < 1:
        return None
    bump = T**2 * (Y - target) ** 2 * prod((Y - y) ** 3 for y in sorted(nodes))
    for n in range(13):
        g = sp.expand(f + bump / 2**n)
        box = tuple(Band(Q(c), Q(c)) for c in reversed(sp.Poly(g, Y).all_coeffs()[:-1]))
        result = admissibility(box)
        if result["status"] == "certified":
            h = coefficients(g)[1]
            return {
                "coefficients": [str(v.lo) for v in box],
                "at": str(target),
                "shift": str(sp.factor(g - f)),
                "magnetic": str(h.subs(Y, target)),
                "signs": result,
            }
    return None
