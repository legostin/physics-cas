"""Separate unavoidable splitting from a model-dependent bound on eigenvectors."""

from fractions import Fraction as Q
from math import factorial

from .casimir_masses import scaled, vacuum_matrix
from .casimir_shells import check, relative, upper
from .evolve_model import coupling, exp_box, point, root
from .levels_models import number
from .mixing_cover import TAU_HI, TAU_LO
from .pendulum_model import calibrate, prepare
from .polygon_response import mode
from .radiative import interval
from .radiative_matrix import FIELD, GAP, project, spectral
from .vacuum_series import Box


def envelope(G, lam, d):
    """Bound 2 |B| / (H⁴ λ⁸) in day⁻² eV⁻⁴ for all smaller scales."""
    check(G > 0 and 0 < lam <= Q(1, 200) and 5 <= d.lo <= d.hi <= 7)
    h = 4 * lam**2
    a, b = d.lo, d.hi
    lo = mode(5, 5) * (a**4 - a)
    j = 15
    finite = sum(mode(5, k) * (b ** (k - 1) + (-1) ** k * b) * h ** (k - 5) for k in range(5, j))
    # mode(5,k) <= k²/(2 k!), d^(k-1)+d <= 2d^(k-1).
    ratio = Q(j + 1, j * j) * b * h
    check(ratio <= Q(1, 2))
    tail = Q(2 * j * j, factorial(j)) * b ** (j - 1) * h ** (j - 5)
    norm = Box(lo, upper(finite + tail))
    gamma = coupling(G)
    high = exp_box(h).hi
    c = relative((gamma * norm * Box(1, high)).scale(20 * 4**5))
    check(c.lo > 0)
    return {
        "s_max": str(h),
        "d": d.record(),
        "K": norm.record(),
        "terms": j - 1,
        "ratio": str(ratio),
        "finite": str(finite),
        "tail": str(tail),
        "exp": str(high),
        "gamma": gamma.record(),
        "coefficient": c.record(),
    }


def at_point(law, lam, H, T):
    c = Q(law["coefficient"][0])
    check(0 < lam and 4 * lam**2 <= Q(law["s_max"]) and H >= 0 and T > 0)
    gap = c * lam**8 * H**4
    cap2 = (TAU_HI / T) ** 2
    upper_H = root(root(cap2 / (c * lam**8)).hi).hi
    out = {
        "gap_lower": str(gap),
        "period_test": str(cap2),
        "upper_ev": str(upper_H),
        "excluded": gap > cap2,
        "fast_days": None,
    }
    if gap:
        out["fast_days"] = str(upper(TAU_HI / root(gap, 100).lo))
    return out


def periods(sq):
    if sq.lo <= 0:
        return None
    a = root(sq.lo, 75).lo
    if not a:
        return None
    return relative(Box(TAU_LO / root(sq.hi, 75).hi, TAU_HI / a)).record()


def split(first, second, diff, cross):
    """Intersect independent bounds on the diagonal splitting, then use repulsion."""
    other = first - second
    h = Box(max(diff.lo, other.lo), min(diff.hi, other.hi))
    low = h.absolute().lo
    if not low:
        return {"status": "open", "difference": h.record()}
    high = cross.absolute().hi
    a, b = (first, second) if h.lo > 0 else (second, first)
    shift = relative(point(high**2 / low)).hi
    fast = relative(a + Box(0, shift))
    slow = relative(b - Box(0, shift))
    return {
        "status": "minimum" if slow.lo > 0 else "open",
        "difference": h.record(),
        "fast_axis": 0 if h.lo > 0 else 1,
        "sin2_max": str(min(Q(1), relative(point(2 * high / low)).hi)),
        "change_max": str(shift),
        "fast": fast.record(),
        "slow": slow.record(),
        "fast_days": periods(fast),
        "slow_days": periods(slow),
    }


def projection(spec, blocks, D, sign):
    """No additional unknown diagonal terms in this comparison."""
    tr = prepare(spec)
    src = spec["source"]
    tuned = calibrate(tr, src)
    if tuned["status"] != "tuned":
        return {"status": "open", "by": tuned["by"]}
    lam = interval(tuned["matched"]["scale"])
    x = lam.power(2)
    rc = src["source"]
    base = vacuum_matrix(blocks[0].group, D, x)
    G = number(src["gravity"])
    H = coupling(G) * Box(0, tr.H**4)
    rows = []
    entries = []
    for v in (*FIELD, GAP):
        raw = spectral(blocks, x, rc["cut"], rc["depth"], v)
        part = relative(scaled(raw, 2, lam) * tr.K.scale(rc["sign"]))
        matter = relative(scaled(project(base, v, lam), 2, lam) * H)
        result = relative(part + matter)
        entries.append(result)
        rows.append(
            {
                "vector": list(v),
                "order": raw["order"],
                "loop": part.record(),
                "matter": matter.record(),
                "total": result.record(),
            }
        )
    law = envelope(G, lam.hi, D.absolute())
    b = Q(law["coefficient"][1]) * tr.H**4 * lam.hi**8 / 2
    bound = relative(Box(0, b).scale(sign))
    direct = relative(scaled(base[1], 2, lam) * H)
    cross = Box(max(direct.lo, bound.lo), min(direct.hi, bound.hi))
    return {
        "id": spec["pick"],
        "scale": lam.record(),
        "matter_ev": str(tr.H),
        "multiplicity": tr.count,
        "law": law,
        "diagonals": rows,
        "direct": direct.record(),
        "paired": bound.record(),
        "mixed": cross.record(),
    } | split(*entries, cross)
