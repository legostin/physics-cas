"""Positive on-shell spin-two residues, averaged in energy squared."""

from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache

from .casimir_shells import PI, check, lower, upper
from .evolve_model import root
from .poles_lattice import ceiling, poles, shell, vectors


@dataclass(frozen=True)
class Search:
    edges: tuple
    speeds: tuple
    weighting: str
    width: Q


@lru_cache(maxsize=128)
def velocity(alpha):
    check(0 <= alpha < Q(1, 2))
    return lower(root(1 - 4 * alpha**2).lo, 10**12)


@lru_cache(maxsize=512)
def area(eta, width):
    """Minimum retained integral of a constant-width Cauchy pole.

    At fixed scale the least integral occurs at either edge. Use
    atan(t) >= t/(1+t²) and atan(t) >= pi/2 - 1/t, t > 0.
    A pole of zero width lies strictly inside the bin.
    """
    check(0 < eta < 1 and 0 <= width <= 1)
    if not width:
        return Q(1)
    t = (1 - eta**2) / width
    return max(t / (1 + t * t), PI.lo / 2 - 1 / t) / PI.hi


def channel_set(grid, energy, eta, search):
    rows = tuple((a, vectors(grid, energy, eta, a), velocity(a)) for a in search.speeds)
    if search.weighting == "single":
        a, n, u = max(rows, key=lambda r: (r[1] * r[2], r[0]))
        return n * u, ((a, n, u),)
    # The vector of channel coefficients is proportional to the square
    # root of the guaranteed velocity of each channel. Use only additional
    # channels from the next shell. Equivalently this is a sum over nested
    # ball counts with nonnegative coefficients (u_i - u_{i+1}).
    count = Q(0)
    last = 0
    for _, n, u in rows:
        check(n >= last)
        count += (n - last) * u
        last = n
    return count, rows


def weight(energy, eta, scale, eff, k, ratio):
    # Half of the single massless photon coefficient to allow for a
    # symmetry factor even for a fixed pair of opposite helicities.
    return eff * k * ratio * eta**4 * energy**2 / (160 * scale.hi * (1 - eta**2))


@lru_cache(maxsize=4096)
def best(grid, scale, energy, search):
    """The search only chooses a witness. Every witness works alone."""
    if not energy:
        return Q(0), None

    def value(e):
        k = poles(grid, energy, e)
        if not k:
            return Q(0)
        eff, _ = channel_set(grid, energy, e, search)
        return weight(energy, e, scale, eff, k, area(e, search.width))

    return max((value(e), e) for e in search.edges)


def response(I, p, E, hc):
    # I multiplies the mean squared overlap on the complete inner shell.
    if I <= 1 or not p:
        return None
    rms = upper(root(1 / I).hi, 10**22)
    if rms >= 1:
        return None
    width = lower(hc.lo * root(2 * p * (1 - rms)).lo / E, 10**12)
    return {"power_max": str(upper(1 / I)), "overlap_max": str(rms), "spread_min_fm": str(width)}


def witness(grid, scale, hc, E, search):
    v, e = best(grid, scale, E, search)
    eff, rows = channel_set(grid, E, e, search)
    a = rows[-1][0]
    info = shell(grid, E, e, a)
    ratio = area(e, search.width)
    check(weight(E, e, scale, eff, info["poles"], ratio) == v)
    # Only the delta model has a finite count controlling the upper
    # bound: nonzero widths could feed in from outside the outer shell.
    ceiling = (
        None if search.width else str(Q(info["pole_ceiling"], 80) * E**2 / (scale.lo * (1 - e**2)))
    )
    return {
        "energy_ev": E,
        "bin": str(e),
        "layers": [[str(x), n, str(y)] for x, n, y in rows],
        "effective": str(eff),
        "area": str(ratio),
        "average": str(v),
        "single_ceiling": ceiling,
        "shape": response(v, grid.p, E, hc),
        **info,
    }


def onset(grid, scale, hc, search, step, cap, keep):
    def query(i):
        return keep * best(grid, scale, i * step, search)[0]

    if grid.cut is not None:
        # Counts in exact annuli may decrease when the inner edge moves.
        b = next((i for i in range(1, cap + 1) if query(i) > 1), None)
    elif query(cap) <= 1:
        b = None
    else:
        # With comparison volumes the positive part is nondecreasing
        # for each fixed bin and nested ball coefficients are nonnegative.
        a, b = 0, cap
        while b - a > 1:
            mid = (a + b) // 2
            if query(mid) > 1:
                b = mid
            else:
                a = mid
    if b is None:
        return {
            "retention": str(keep),
            "status": "open",
            "limit_ev": cap * step,
            "last": str(query(cap)),
        }
    a = b - 1
    check(query(a) <= 1 < query(b))
    w = witness(grid, scale, hc, b * step, search)
    return {
        "retention": str(keep),
        "status": "excess",
        "first_ev": b * step,
        "previous_ev": a * step,
        "previous": str(query(a)),
        "lower": str(query(b)),
        "witness": w,
    }


def whole(grid, scale, search, step, cap):
    """Upper bound for all continuous energies up to an edge on the grid.

    Overcount all transverse poles and all wrapped sine and cosine pairs.
    Extra poles carrying wrapped momentum are outside this projection.
    """
    if search.width:
        return None
    eta = max(search.edges)

    def bound(i):
        e = i * step
        q = e / grid.lo
        k = ceiling(grid, grid.p, q) - 1
        n = ceiling(grid, grid.d, q / 2) if max(search.speeds) else 1
        return Q(k * n, 80) * e**2 / (scale.lo * (1 - eta**2)), k, n

    a, b = 0, cap + 1
    while b - a > 1:
        mid = (a + b) // 2
        if bound(mid)[0] <= 1:
            a = mid
        else:
            b = mid
    h, k, n = bound(a)
    return {
        "energy_ev": a * step,
        "max_bin": str(eta),
        "upper": str(h),
        "poles_max": k,
        "pairs_max": n,
    }


def scan(grid, scale, hc, plan):
    search, step, cap, retention, targets = plan
    found = [onset(grid, scale, hc, search, step, cap, k) for k in retention]
    rows = [witness(grid, scale, hc, E, search) for E in targets]
    control = whole(grid, scale, search, step, cap)
    if control and found[0]["status"] == "excess":
        check(control["energy_ev"] < found[0]["first_ev"])
    return {
        "dimension": grid.n,
        "wrapped": grid.d,
        "transverse": grid.p,
        "cut": grid.cut,
        "continuous": control,
        "kk_ev": [str(grid.lo), str(grid.hi)],
        "search": found,
        "tests": rows,
        "status": "excess" if found[0]["status"] == "excess" else "open",
    }
