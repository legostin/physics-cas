"""All-orders mixing test for an exponential with correlated mass and volume."""

from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial

from .casimir_shells import lower as down
from .casimir_shells import upper as up
from .polygon_orbit import check


@lru_cache(maxsize=2048)
def mode(m, k):
    """Minus one half of the B curvature of the angular exponential at order k."""
    return Q(
        sum(comb(k, j) * (k - 2 * j) ** 2 for j in range(k + 1) if (k - 2 * j) % m == 0),
        2 ** (k + 1) * factorial(k),
    )


def critical(m, h):
    """Enclose (1-d*)/s^m for every 0<s≤h without subtracting nearly equal responses."""
    check(3 <= m <= 31 and m % 2 == 1 and 0 < h <= 1)
    stop = 2 * m + 12
    j = stop + 1
    tail = Q(2 * j**3, factorial(j))
    check(Q((j + 1) ** 2, j**3) * h <= Q(1, 2))
    odd = [(k, mode(m, k)) for k in range(m, stop + 1, 2)]
    even = [(k, mode(m, k)) for k in range(2 * m, stop + 1, 2)]
    # The omitted series here is bounded by sum k^3 h^(k-p)/k!.
    A = up(sum(c * (k - 2) * h ** (k - m) for k, c in odd) + tail * h ** (j - m), 10**120)
    E = up(sum(2 * c * h ** (k - 2 * m) for k, c in even) + tail * h ** (j - 2 * m), 10**120)
    a, b = mode(m, m), mode(m, 2 * m)
    check(a > 0 and b > 0)
    floor = down(1 - E * h**m / a, 10**32)
    check(0 < floor < 1)
    lowA = down(a * sum(floor**i for i in range(m - 2)), 10**120)
    lowE = down(b * (1 + floor ** (2 * m - 2)), 10**120)
    return {
        "order": stop,
        "s_max": str(h),
        "odd": str(a),
        "even": str(b),
        "finite": [[k, str(c)] for k, c in sorted(odd + even)],
        "tail": str(tail),
        "A": [str(lowA), str(A)],
        "E": [str(lowE), str(E)],
        "floor": str(floor),
        "gap": [str(lowE / A), str(E / lowA)],
        "limit": str(2 * b / (a * (m - 2))),
    }


def classify(m, h, coupling, edge):
    """The sign refers to d_A d_B in the polygon coordinates.

    Strip the angle-independent exponential, average over the copies, and
    use unit, positive coefficient. The returned lower bound is multiplied by s^k.
    """
    a, b = map(Q, coupling)
    lead, even = map(Q, (edge["odd"], edge["even"]))
    un = lead - Q(edge["E"][1]) * h**m / 2
    check(0 < un <= lead and a <= b)
    status = "open"
    power = None
    lower = None
    if b < -1:
        status = "negative"
        power = m
        lower = lead * ((-b) ** (m - 1) + b)
    elif b == -1:
        status = "negative"
        power = 2 * m
        lower = 2 * even
    elif a > 0:
        status = "negative"
        power = m
        lower = un * a
    elif a == b == 0:
        status = "zero"
    elif -1 < a <= b < 0:
        # For d=-D the normalized derivative is
        # d [(1-d) A(d,s) - s^m E(d,s)]. Only need A≥c_m.
        delta = (1 + a) * lead - h**m * Q(edge["E"][1])
        if delta > 0:
            status = "positive"
            power = m
            lower = (-b) * delta
    return {
        "status": status,
        "power": power,
        "lower": str(lower) if lower is not None else None,
        "normalization": "s=4*lambda^2",
        "canonical": [str(a), str(b)],
    }
