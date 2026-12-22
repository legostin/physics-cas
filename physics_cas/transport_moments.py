"""Sign certificates for (w F')' independent of any polynomial dictionary."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations, pairwise
from math import isqrt

from .bridge_models import num
from .transport_models import TIME, check

UNIT = 10**18


def log_bounds(ratio):
    """Positive atanh series. Round outward only after bounding its tail."""
    check(ratio >= 1)
    z = (ratio - 1) / (ratio + 1)
    n = 32
    lo = 2 * sum(z**i / i for i in range(1, 2 * n, 2))
    hi = lo + 2 * z ** (2 * n + 1) / ((2 * n + 1) * (1 - z * z))
    return Q(int(lo * UNIT), UNIT), Q(-((-hi * UNIT) // 1), UNIT)


def root_hi(x):
    n = isqrt(int(x * UNIT**2))
    return Q(n + int(n * n < x * UNIT**2), UNIT)


@dataclass(frozen=True)
class Node:
    x: Q
    w: Q
    y: Q
    dy: Q
    v: Q | None
    dv: Q
    rho: Q | None


def nodes(spec, p):
    m = spec["moments"]
    check(
        isinstance(m, dict)
        and {"value", "rate", "k"} <= set(m) <= {"value", "rate", "k", "rho", "radius"}
    )
    k = num(m["k"])
    check(k >= 0 and 1 + k * p.origin > 0)
    value, rate = m["value"], m["rate"]
    f = p.channels[value][0]
    v = p.channels[rate][0]
    check(
        f in p.states and v in p.states and p.rates[f] == v,
        "Нужна пара прямых каналов с уравнением F' = V",
    )
    y0 = p.states[f].subs(TIME, p.origin)
    check(y0.is_Rational, "Нужно известное начальное значение")
    rho = m.get("rho", {})
    check(isinstance(rho, dict))
    table = {}
    for row, obs in zip(spec["data"], p.train, strict=True):
        _, ch, t, *_ = row
        if ch not in (value, rate):
            continue
        x = num(t)
        item = table.setdefault(x, {})
        check(x > p.origin and ch not in item)
        item[ch] = obs
    check(1 <= len(table) <= 32)
    result = [Node(p.origin, 1 + k * p.origin, Q(y0), Q(0), None, Q(0), None)]
    labels = []
    for x, entry in sorted(table.items()):
        check(set(entry) == {value, rate}, "Нужен один отсчёт каждого канала в каждой точке")
        a, b = entry[value], entry[rate]
        labels.append(a.name)
        r = num(rho[a.name]) if a.name in rho else None
        check(r is None or abs(r) < 1)
        result.append(Node(x, 1 + k * x, a.y, a.width, b.y, b.width, r))
    check(not rho or set(rho) == set(labels))
    return result, k


def step(a, b, k):
    if not k:
        return b.x - a.x, b.x - a.x
    l, h = log_bounds(b.w / a.w)
    return l / k, h / k


def contrast(a, b, k, side, radius):
    # The two one-sided residuals compare the weighted mean rate with
    # either endpoint. The support of an ellipse is a convex norm, so
    # endpoint bounds also cover every enclosed clock increment.
    if side == "direct":
        low = high = b.w * b.v - a.w * a.v
        error = a.w * a.dv + b.w * b.dv
    else:
        left = side == "left"
        node, other = (a, b) if left else (b, a)
        sign = 1 if left else -1
        centers = []
        widths = []
        for dt in step(a, b, k):
            c = dt * node.w
            centers.append(sign * (b.y - a.y - c * node.v))
            u = node.dy
            z = c * node.dv
            widths.append(
                other.dy
                + (
                    u + z
                    if node.rho is None
                    else root_hi(u * u + z * z + 2 * sign * node.rho * u * z)
                )
            )
        low, high = min(centers), max(centers)
        error = max(widths)
    lower, upper = low - radius * error, high + radius * error
    direction = 1 if lower > 0 else -1 if upper < 0 else 0
    gap = max(Q(0), low, -high)
    return {
        "interval": [str(a.x), str(b.x)],
        "side": side,
        "center": [str(low), str(high)],
        "uncertainty": str(error),
        "range": [str(lower), str(upper)],
        "direction": direction,
        "safe_below": str(gap / error) if error else (None if gap else "0"),
    }


def chain(items):
    """Longest alternating sequence on disjoint open intervals. Then
    maximize its weakest certified error multiplier.
    """

    def score(seq):
        values = [Q(items[i]["safe_below"]) for i in seq if items[i]["safe_below"] is not None]
        return (len(seq), not values, min(values, default=Q(0)))

    paths = {}
    for i in sorted(range(len(items)), key=lambda j: Q(items[j]["interval"][1])):
        p = items[i]
        if not p["direction"]:
            continue
        candidates = [
            seq + [i]
            for j, seq in paths.items()
            if items[j]["direction"] != p["direction"]
            and Q(items[j]["interval"][1]) <= Q(p["interval"][0])
        ]
        paths[i] = max([[i], *candidates], key=score)
    return max(paths.values(), key=score, default=[])


def reversals(points, k, radius):
    """Look for a two-point certificate even on the enclosing boxes.
    Keep a short positive partial sum for kernel verification.
    """
    if k != 1 or points[0].x != 0 or points[0].y != 0:
        return []
    results = []
    for a, b in combinations(points[1:], 2):
        lower = a.v - radius * a.dv
        upper = b.v + radius * b.dv
        cap = a.y + radius * a.dy
        if lower <= 0 or a.w * lower <= b.w * upper:
            continue
        x = a.x / (2 + a.x)
        s = Q(0)
        for n in range(1, 9):
            s += 2 * x ** (2 * n - 1) / (2 * n - 1)
            if s * a.w * lower > cap:
                results.append(
                    {
                        "a": str(a.x),
                        "b": str(b.x),
                        "cap": str(cap),
                        "lower": str(lower),
                        "upper": str(upper),
                        "sum": str(s),
                        "terms": n,
                    }
                )
                break
    return results


def interpolant(points):
    """A positive C1 rate through all centres in the relaxed pair model.
    Setting the outer pairs of Bernstein coefficients equal makes the
    rate derivative zero at knots. Integration averages the five controls.
    """
    pieces = []
    for a, b in pairwise(points):
        v = a.v if a.v is not None else b.v
        mid = 5 * (b.y - a.y) / (b.x - a.x) - 2 * v - 2 * b.v
        controls = [v, v, mid, b.v, b.v]
        if min(controls) <= 0:
            return None
        check(sum(controls) * (b.x - a.x) == 5 * (b.y - a.y))
        pieces.append({"interval": list(map(str, (a.x, b.x))), "rate": list(map(str, controls))})
    return pieces


def analyze(spec, p):
    points, k = nodes(spec, p)
    radius = num(spec["moments"].get("radius", "1"))
    check(radius >= 0)
    tests = [
        contrast(a, b, k, side, radius)
        for a, b in combinations(points, 2)
        for side in (("left", "right", "direct") if a.v is not None else ("right",))
    ]
    direct = [r for r in tests if r["side"] == "direct"]
    return {
        "tests": tests,
        "positive_witness": interpolant(points),
        "reversals": reversals(points, k, radius),
        "chain": chain(tests),
        "rate_only": [direct[i] for i in chain(direct)],
    }
