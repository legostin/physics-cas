"""A finite trial at another integer flux, using one enclosed initial minimum."""

from fractions import Fraction as Q

from . import dilation as d
from . import flux
from . import flux_bounds as fb
from .barrier import SOURCE
from .casimir_shells import check
from .vacuum_series import Box


def shear(row, j):
    c = Q(row["center"][j])
    r = fb.S * Q(row["proof"]["position_error"])
    return Box(c - r, c + r)


def terms(row):
    # Use the theorem at the unknown critical point, not just at its centre.
    ell = (d.TWO_PI.power(3) * d.monomial(row, [0, 0, -1, -1, -1, 0, -1])).scale(8)
    a = d.monomial(row, [-1, -1, 0, 0, 1, 0, 0]).scale(4)
    u = (d.TWO_PI.power(3) * d.monomial(row, [-1, 0, 0, -1, 0, -1, -1])).scale(
        Q(2 * row["flux"][0], 3)
    )
    x, w = shear(row, 7), shear(row, 9)
    K = (d.TWO_PI.power(8) * d.monomial(row, [-1] * 7)).scale(8 * 10**36)
    xx, ww = x.absolute().power(2), w.absolute().power(2)
    A = (K * ((a - ell).absolute().power(2) + ell.power(2) * (ww + xx + xx * ww))).scale(Q(1, 4))
    J = (K * u * ell * w * x).scale(Q(1, 2))
    return fb.emit(A, 16), fb.emit(J, 16)


def info(key):
    x, y, g = key
    return flux.coordinates(list(flux.lift(x, y, g, round(Q(-x, 12)), round(Q(-y, 12)))))


def trial(s, submitted=None):
    check(
        set(s) == {"mode", "start", "factor", "seed"}
        and type(s["factor"]) is int
        and 2 <= s["factor"] <= 10000,
        "Задайте целый множитель от 2 до 10000",
    )
    flux.parameters({"mode": "lift", "flux": s["start"], "fiber": [0, 0]})
    x, y, g = s["start"]
    r = s["factor"]
    check(g > 0 and y > 0 and x % r == 0 and g % r == 0, "Конечные потоки должны быть целыми")
    start, end = info((x, y, g)), info((x // r, r * y, g // r))
    z = d.minimum({"mode": "minimum", "raw": start["raw"], "seed": s["seed"]}, submitted)
    row = z["row"]
    A, J = terms(row)
    v, u = Box(*map(Q, A)), Box(*map(Q, J))
    e = flux.energy(row)
    # B=0. Keeping the x shear fixed is essential for this simple polynomial.
    check((v - u).lo > 0)
    shift = (v.scale(1 + Q(1, r)) - u).scale(1 - Q(1, r))
    value = e - shift
    status = "negative" if value.hi < 0 else ("positive" if value.lo > 0 else "unresolved")
    return {
        "status": status,
        "source": SOURCE,
        "row": row,
        "destination": end,
        "scope": "trial only, (4.15), inverse volume included, b=0, tilt 5/6",
        "units": "10^-36 M4^4",
        "A": A,
        "J": J,
        "defect": (v.scale(2) - u).record(),
        "drop": shift.record(),
        "normalized": value.record(),
        "energy": value.scale(r**14).record(),
        "gauge_squared_factor": r**6,
        "planck_squared_factor_cubed": str(Q(1, r**20)),
    }
