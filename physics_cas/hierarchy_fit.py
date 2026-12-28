"""Sharp relaxation with a common affine drift and bounded relative calibration."""

from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import pairwise, permutations
from math import lcm

from . import budget_fit
from .expressions import symbols
from .holdout_rows import Reading
from .holdout_wave import Scale
from .levels_models import number


def check(ok, why="Проверьте постановку задачи hierarchy"):
    if not ok:
        raise ValueError(why)


@dataclass(frozen=True)
class Pair:
    i: int
    j: int
    gap: Q
    first: Q
    last: Q
    cross: bool

    @classmethod
    def load(cls, raw):
        check(isinstance(raw, list) and len(raw) == 6)
        i, j, a, b, c, other = raw
        check(
            all(type(z) is int and 0 <= z < 10**6 for z in (i, j))
            and i != j
            and type(other) is bool
        )
        x, y, z = map(number, (a, b, c))
        check(y <= z)
        return cls(i, j, x, y, z, other)

    def record(self):
        return [self.i, self.j, str(self.gap), str(self.first), str(self.last), self.cross]

    def slope(self, sign):
        # 2A >= gap - jump*cross + slope*abs(drift).
        return -self.last if sign == 1 else self.first


def compile_rows(spec):
    check(
        isinstance(spec, dict)
        and {"series", "multiplier"} <= spec.keys() <= {"series", "multiplier", "scale"}
    )
    tables = spec["series"]
    k = number(spec["multiplier"])
    check(isinstance(tables, dict) and tables and k >= 0)
    symbols(list(tables))
    scale = Scale.load(spec["scale"]) if "scale" in spec else None
    groups = {}
    for group, values in sorted(tables.items()):
        check(isinstance(values, dict) and values)
        symbols(list(values))
        table = []
        for n, row in sorted(values.items()):
            x = Reading.load(row)
            check(not x.inverse or scale is not None, "При обращении отношения нужна шкала")
            band = x.convert(scale, k) if scale else x.gate(k)
            table.append(((x.l + x.r) / 2, x.l, x.r, band.low, band.high, group, n))
        groups[group] = table
    check(3 <= sum(map(len, groups.values())) <= 192)
    return [row for table in groups.values() for row in table]


def pairs(rows):
    return [
        Pair(i, j, x[3] - y[4], x[1] - y[2], x[2] - y[1], x[5] != y[5])
        for (i, x), (j, y) in permutations(enumerate(rows), 2)
    ]


def triples(rows):
    # Within each sensor the offset cancels exactly, even for free jumps.
    for group in sorted({r[5] for r in rows}):
        data = sorted(r[:5] + (i,) for i, r in enumerate(rows) if r[5] == group)
        if len(data) >= 3:
            yield from budget_fit.collect(data)


def offsets(rows, b, amplitude, limit):
    """Construct the intercept of every sensor. Only needed when raw rows are available."""
    bounds = {}
    for _, l, h, y, z, k, _ in rows:
        lo = y - max(l * b, h * b) - amplitude
        hi = z - min(l * b, h * b) + amplitude
        if k in bounds:
            u, v = bounds[k]
            lo, hi = max(lo, u), min(hi, v)
        check(lo <= hi)
        bounds[k] = (lo, hi)
    ref = min(hi for _, hi in bounds.values())
    result = {k: max(ref, lo) for k, (lo, _) in bounds.items()}
    check(limit is None or max(result.values()) - min(result.values()) <= limit)
    return result


@dataclass(frozen=True)
class Line:
    gap: int
    slope: int
    index: int


def solve(lines, denom):
    """Minimize max(0, g_i + m_i v) on v>=0 with integer comparisons.

    Use an active decreasing line on the left, increasing or flat on the
    right. A higher line at the crossing replaces one side. Its slope need
    not be adjacent, and no line can be picked twice in a given role.
    """
    z = Line(0, 0, -1)
    left = max(lines, key=lambda x: (x.gap, x.slope), default=z)
    if left.gap <= 0:
        return Q(0), Q(0), []
    if left.slope >= 0:
        return Q(left.gap, denom), Q(0), [(left.index, Q(1))]
    right = z
    for _ in range(len(lines) + 1):
        n = left.gap - right.gap
        d = right.slope - left.slope
        check(n > 0 and d > 0)
        best = max(lines, key=lambda x: x.gap * d + x.slope * n)
        y = left.gap * d + left.slope * n
        v = best.gap * d + best.slope * n
        if v == y:
            mix = [
                (t.index, Q(w, d))
                for t, w in ((left, right.slope), (right, -left.slope))
                if w and t.index >= 0
            ]
            return Q(y, d * denom), Q(n, d), mix
        check(v > y)
        if best.slope >= 0:
            right = best
        else:
            left = best
    raise ArithmeticError("Не удалось построить огибающую")


def coefficients(cuts, sign, limit):
    indices = [i for i, c in enumerate(cuts) if limit is not None or not c.cross]
    unit = lcm(
        (limit or Q(0)).denominator,
        *(v.denominator for i in indices for v in (cuts[i].gap, cuts[i].slope(sign))),
    )
    check(unit.bit_length() <= 4096)
    lines = []
    for i in indices:
        item = cuts[i]
        gap = item.gap - (limit if item.cross else Q(0))
        lines.append(Line(int(gap * unit), int(item.slope(sign) * unit), i))
    return unit, lines


def witness(cuts, sign, limit, unit, lines, removed):
    usable = (
        lines
        if not removed
        else [x for x in lines if cuts[x.index].i not in removed and cuts[x.index].j not in removed]
    )
    value, slope, mix = solve(usable, unit)
    check(value >= 0 and slope >= 0)
    n, d = slope.numerator, slope.denominator
    target = value * unit * d
    check(
        target.denominator == 1 and all(x.gap * d + n * x.slope <= target.numerator for x in usable)
    )
    gap = sum((cuts[i].gap * w for i, w in mix), Q(0))
    credit = sum((w for i, w in mix if cuts[i].cross), Q(0))
    check(limit is not None or not credit)
    check(gap - credit * (limit or 0) == value)
    check(
        not mix
        or (
            all(w > 0 for _, w in mix)
            and sum(w for _, w in mix) == 1
            and sum(cuts[i].slope(sign) * w for i, w in mix) >= 0
        )
    )
    return {
        "lower": str(value / 2),
        "drift": str(sign * slope),
        "support": [[i, str(w)] for i, w in mix],
        "ids": sorted({j for i, _ in mix for j in (cuts[i].i, cuts[i].j)}),
        "original_gap": str(gap),
        "credit": str(credit),
    }


def trace(cuts, sign, limit, depth):
    unit, lines = coefficients(cuts, sign, limit)
    cases = {}

    def visit(bad):
        if bad in cases:
            return
        w = witness(cuts, sign, limit, unit, lines, bad)
        cases[bad] = w
        if len(bad) < depth and Q(w["lower"]):
            for i in w["ids"]:
                visit(bad | {i})

    visit(frozenset())
    return cases


def cover(cases, losses):
    options = [(Q(w["lower"]), sorted(bad), w) for bad, w in cases.items() if len(bad) <= losses]
    value, removed, best = min(options, key=lambda x: (x[0], x[1]))
    seen = set()
    used = []
    for _, _, w in options:
        ids = frozenset(w["ids"])
        if value and ids not in seen:
            seen.add(ids)
            used.append(w)
    return {"lower": str(value), "removed": removed, "drift": best["drift"], "cover": used}


def jump_threshold(cuts, sign, capacity, limit=128):
    """Minimum jump at a specified amplitude, via exact lower cuts.

    Each active dual pair defines a necessary affine inequality in the jump.
    Re-solving at the bound either improves it strictly or gives a witness.
    """
    check(capacity >= 0)
    trial = Q(0)
    steps = []
    for _ in range(limit):
        unit, lines = coefficients(cuts, sign, trial)
        w = witness(cuts, sign, trial, unit, lines, set())
        steps.append(w)
        if Q(w["lower"]) <= capacity:
            return {
                "minimum": str(trial),
                "drift": w["drift"],
                "steps": steps,
                "status": "attained",
            }
        if not Q(w["credit"]):
            return {"minimum": None, "steps": steps, "status": "impossible"}
        nxt = (Q(w["original_gap"]) - 2 * capacity) / Q(w["credit"])
        check(nxt > trial)
        trial = nxt
    return {"minimum": str(trial), "steps": steps, "status": "lower_bound"}


def calibration(cuts, capacity, rows=None):
    results = {k: jump_threshold(cuts, s, capacity) for k, s in (("positive", 1), ("negative", -1))}
    finite = [v for v in results.values() if v["minimum"] is not None]
    if not finite:
        return {"status": "impossible", "sides": results}
    lower = min(Q(v["minimum"]) for v in finite)
    wins = [v for v in finite if v["status"] == "attained" and Q(v["minimum"]) == lower]
    r = {"status": "attained" if wins else "lower_bound", "minimum": str(lower), "sides": results}
    if wins:
        r["drift"] = wins[0]["drift"]
        if rows is not None:
            r["offsets"] = {
                k: str(v) for k, v in offsets(rows, Q(r["drift"]), capacity, lower).items()
            }
    return r


def analyze(cuts, curvature, limit, depth, rows=None):
    directions = {k: trace(cuts, s, limit, depth) for k, s in (("positive", 1), ("negative", -1))}
    levels = []
    for losses in range(depth + 1):
        sides = {k: cover(a, losses) for k, a in directions.items()}
        chosen = min(sides.values(), key=lambda s: Q(s["lower"]))
        a, b = Q(chosen["lower"]), Q(chosen["drift"])
        removed = chosen["removed"]
        amplitude = {"lower": str(a), "sides": sides, "drift": str(b), "removed": removed}
        if rows is not None:
            data = [r for i, r in enumerate(rows) if i not in removed]
            amplitude["offsets"] = {k: str(v) for k, v in offsets(data, b, a, limit).items()}
        value, bad, cert = budget_fit.robust(curvature, losses)
        bend = {"lower": str(value), "losses": losses, "removed": bad, "cover": cert}
        levels.append({"losses": losses, "amplitude": amplitude, "curvature": bend})
    return levels


def price_line(w):
    return Q(w["original_gap"]) / 2, Q(w["credit"]) / 2


def price(w, jump):
    a, b = price_line(w)
    return a - b * jump


def frontier(cuts, sign, limit=256):
    """Exact piecewise affine optimum in the allowed jump for one sign of the drift.

    Each dual support is a global minorant. At two touching points the
    intervening segment is feasible by linear interpolation of both primal
    solutions. Check intersections until no intermediate facet remains.
    """

    def at(j):
        return trace(cuts, sign, j, 0)[frozenset()]

    left, right = at(Q(0)), at(None)
    stack = [(left, right)]
    facets = []
    vertices = [["0", left["lower"], left["drift"]]]
    work = 0
    while stack:
        first, second = stack.pop()
        x, y = price_line(first)
        v, w = price_line(second)
        if (x, y) == (v, w):
            facets.append(first)
            continue
        check(x >= v and y > w)
        point = (x - v) / (y - w)
        work += 1
        check(work <= limit, "Слишком много граней зависимости от калибровки")
        test = at(point)
        z = price(first, point)
        check(z == price(second, point) and Q(test["lower"]) >= z)
        if Q(test["lower"]) == z:
            facets.append(first)
            vertices.append([str(point), str(z), test["drift"]])
        else:
            stack.extend([(test, second), (first, test)])
    if price_line(facets[-1]) != price_line(right):
        facets.append(right)
    check(len(facets) == len(vertices))
    check(not Q(facets[-1]["credit"]))
    check(all(Q(a[0]) <= Q(b[0]) for a, b in pairwise(vertices)))
    return {"facets": facets, "vertices": vertices}


def query(paths, jump):
    """The two signed problems are convex separately. Their minimum need not be."""
    return min(max(price(v, jump) for v in path["facets"]) for path in paths.values())
