"""An attainable spectrum on a flat torus, without the clock constraints."""

from fractions import Fraction as Q
from math import floor

from .casimir_shells import check, lower, shells, upper
from .evolve_model import root
from .exposure_regimes import nth
from .mixing_cover import TAU_HI, TAU_LO
from .opacity_frames import UNIT


def reduced(n, G, M):
    c = Q("6.62607015e-34") * 299792458**5 * M**n / (4 * G * Q("1.602176634e-19") ** 2)
    lo = nth(c / TAU_HI ** (n + 2), n + 2).lo
    hi = nth(c / TAU_LO ** (n + 2), n + 2).hi
    return lower(lo, UNIT), upper(hi, UNIT)


def response(z, sizes, m2, unit, round_up):
    """Certified Dirac sum at E²/4 = m² + z b M²."""
    s = m2 + unit * z
    num = Q(0)
    terms = []
    for k in range(1, floor(z) + 1):
        multiplicity = sizes[k]
        if not multiplicity:
            continue
        c = m2 + unit * k
        w = root((s - c) * (2 * s + c) ** 2 / (4 * s**3))
        r = upper(w.hi, UNIT) if round_up else lower(w.lo, UNIT)
        num += multiplicity * r
        terms.append([k, multiplicity, str(r)])
    return num, terms


def uniform(n, d, G, M, p):
    lo, hi = reduced(n, G, M)
    result = {"gravity_ev": [str(lo), str(hi)]}
    if M < p.m * p.momentum or lo < p.m * p.minimum:
        return result | {"status": "outside"}
    sizes = shells(d, 256)
    t = p.threshold
    m2 = p.m**2
    unit = p.stiffness * M**2
    a, b = Q(0), Q(2)
    while response(b, sizes, m2, unit, False)[0] <= t:
        b *= 2
        if b > 256:
            return result | {"status": "open"}
    for _ in range(31):
        middle = (a + b) / 2
        if response(middle, sizes, m2, unit, True)[0] <= t:
            a = middle
        elif response(middle, sizes, m2, unit, False)[0] > t:
            b = middle
        else:
            break
    start = lower(2 * root(m2 + unit * a).lo / hi, UNIT)
    stop = upper(2 * root(m2 + unit * b).hi / lo, UNIT)
    first, low = response(a, sizes, m2, unit, True)
    last, high = response(b, sizes, m2, unit, False)
    check(first <= t < last and start < stop)
    status = "quiet" if p.fraction <= start else "loud" if p.fraction >= stop else "open"
    return result | {
        "status": status,
        "crossing": [str(start), str(stop)],
        "z": [str(a), str(b)],
        "ratio": [str(first), str(last)],
        "upper_terms": low,
        "lower_terms": high,
    }
