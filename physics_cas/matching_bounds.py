"""Certified local inversion with two external controls and ten fields."""

from fractions import Fraction as Q
from functools import lru_cache
from math import ceil, prod

from . import dilation
from . import flux_bounds as fb
from . import isolate_system as sys
from .box_jet import ZERO, gram, ldl
from .casimir_shells import check
from .vacuum_series import Box

N = fb.N
GAUGE = tuple(
    sum(fb.logs([Q(i == j) for i in range(7)])[:6]) if j < 7 else Q(0) for j in range(N + 2)
)
PREC = 10**32


def point(x):
    return Box(x, x)


def energy_box(target):
    interval = target if isinstance(target, Box) else point(target)
    return dilation.inverse(fb.UNIT.box()) * interval


def system(xyz, c, p6, target):
    energy = fb.data(xyz, c, vary=True)
    e = energy.energy
    err = Box(-energy.error, energy.error)
    n = N + 2
    hh = [
        [e.hess.get((min(i, j), max(i, j)), ZERO).box() + err for j in range(n)] for i in range(n)
    ]
    g = [e.grad.get(i, ZERO).box() + err for i in range(n)]
    # Last component is (P6(t)-P6_target)/P6(0).
    f = [
        *g[:N],
        e.value.box() + err - energy_box(target),
        point(Q(1)) - p6.scale(Q(1, prod(c[:6]))),
    ]
    return energy, f, [*hh[:N], g, list(map(point, GAUGE))], hh


def rounded(x):
    return Q(round(x * PREC), PREC)


def refine(xyz, c, p6, target):
    _, f, j, _ = system(xyz, c, p6, target)
    delta = fb.solve(
        [[sys.mid(v, 10**31) for v in row] for row in j], [-sys.mid(v, 10**31) for v in f]
    )
    # exp(h) = 1+h+O(h²). The corrected point is only a proposal.
    lengths = [rounded(x * (1 + u)) for x, u in zip(c[:7], fb.logs(delta), strict=True)]
    shears = [rounded(c[i] + fb.S * delta[i]) for i in range(7, N)]
    return (rounded(xyz[0] * (1 + delta[N])), xyz[1], rounded(xyz[2] * (1 + delta[N + 1]))), tuple(
        lengths + shears
    )


def improve(flux, c):
    e = fb.data(flux, c).energy

    def mid(z):
        return sys.mid(z.box(), 10**31)

    rhs = [-mid(e.grad.get(i, ZERO)) for i in range(N)]
    h = [[mid(e.hess.get((min(i, j), max(i, j)), ZERO)) for j in range(N)] for i in range(N)]
    d = fb.solve(h, rhs)
    return tuple(
        [rounded(x * (1 + u)) for x, u in zip(c[:7], fb.logs(d), strict=True)]
        + [rounded(c[i] + fb.S * d[i]) for i in range(7, N)]
    )


REFERENCE = (1, 1, 79966)


@lru_cache(maxsize=4)
def reference(c):
    row = fb.certify(REFERENCE, c)
    return row, dilation.monomial(row, [1] * 6 + [0])


def positive_jet(v, t):
    return Box(v * (1 - t), v / (1 - t)) if v >= 0 else positive_jet(-v, t).scale(-1)


def responses(proof, c, p6):
    by_index = {tuple(t["index"]): dilation.extract(t, "entry") for t in proof["responses"]}
    answer = {}
    for j, key, weight in (
        (10, "energy", dilation.inverse(fb.UNIT.box())),
        (11, "log_gauge_squared", p6.scale(Q(-1, prod(c[:6])))),
    ):
        terms = {
            name: by_index[i, j] * weight
            for i, name in ((6, "log_Z"), (10, "log_abs_x"), (11, "log_G"))
        }
        terms["log_planck_squared"] = terms["log_Z"] - point(Q(j == 11))
        answer[key] = {k: fb.emit(v, 13) for k, v in terms.items()}
    return answer


def isolate(xyz, c, p6, target):
    check(xyz[0] != 0 and xyz[2] > 0)
    data, f, j, h = system(xyz, c, p6, target)
    # The first block is a projection of the full gradient. Derivative
    # variation is controlled in operator norm, not entry by entry.
    third = ceil(data.third)
    h0 = ceil(sys.norm(sys.flat(h)))
    speed = third + h0 + ceil(third * fb.RADIUS) + 26
    proof = sys.enclose(
        f, j, speed, fb.RADIUS, entries=[(i, j) for i in (6, 10, 11) for j in (10, 11)]
    )
    r = Q(proof["radius"])
    center_floor = Q(1, 5)
    delta = fb.upper(data.error, 24)
    ldl(data.energy.hess, N, center_floor, delta)
    g = gram(data.energy.hess, N, center_floor, delta)
    check(third * r < center_floor and data.wall >= Q(1, 10**9))
    x, y, z = xyz
    decision = {
        "center": list(map(str, c)),
        "controls": [str(x), y, str(z)],
        "proof": proof
        | {
            "field_floor": str(center_floor - third * r),
            "center_floor": str(center_floor),
            "wall_floor": str(Q(int(data.wall * 10**9), 10**9)),
            "gram": g,
            "third": third,
            "full_hessian_bound": h0,
        },
        "x": fb.emit(positive_jet(x, r), 14),
        "G": fb.emit(positive_jet(z, r), 12),
        "Z": fb.emit(positive_jet(c[6], r), 14),
    }
    zinterval = dilation.extract(decision, "Z")
    mass = (p6 * zinterval * dilation.inverse(dilation.TWO_PI.power(8))).scale(Q(1, 8))
    decision["planck_squared"] = fb.emit(mass, 3)
    decision["response"] = responses(proof, c, p6)
    return decision
