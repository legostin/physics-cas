"""Sparse separating forecasts for two continuous one-parameter hypotheses."""

from dataclasses import dataclass
from fractions import Fraction as Q

from .contrast import dot
from .dual_scale import Fit, minimize
from .evolve_model import Box
from .levels_models import number
from .mixing_cover import check
from .relay import named
from .repair_fit import pack, unpack
from .segment_signal import Arc, contrast, readings


@dataclass(frozen=True)
class Slot:
    key: str
    time: Q
    columns: tuple
    cost: Q
    left: Arc
    right: Arc

    def row(self, sign):
        a, b, c = self.left.scale(sign).linear()
        d, e, f = self.right.scale(-sign).linear()
        return (tuple(sign * x for x in self.columns), (-b, -c, -e, -f), self.cost, a + d)

    def at(self, u, v):
        return self.left.at(u) - self.right.at(v)


def calendar(spec):
    keys = spec.keys()
    basic = {"instruments", "resolution"}
    if keys == basic | {"times"}:
        t = spec["times"]
        check(isinstance(t, list) and 1 <= len(t) <= 8192)
        values = list(map(number, t))
        check(sorted(set(values)) == values)
        return values
    check(keys == basic | {"first", "step", "count"})
    start, step = map(number, (spec["first"], spec["step"]))
    n = spec["count"]
    check(type(n) is int and 1 <= n <= 8192 and step > 0)
    return [start + step * i for i in range(n)]


def columns(row):
    key = row["kind"]
    opts = {"radius", "weight", "background", "kind"}
    if key == "gravity":
        opts.add("charges")
        check(isinstance(row.get("charges"), list) and len(row["charges"]) == 4)
    check(row.keys() == opts and key in ("clock", "gravity"))
    check(row["background"] in ("zero", "level", "line"))
    check(number(row["weight"]) > 0)
    return ("zero", "level", "line").index(row["background"])


def slots(A, B, spec):
    check(isinstance(spec, dict))
    times = calendar(spec)
    grid = spec["resolution"]
    check(type(grid) is int and 1 <= grid <= 256)
    d = spec["instruments"]
    keys = named(d, 4)
    check(all(isinstance(d[k], dict) for k in keys) and len(times) * len(keys) <= 10000)
    n = {k: columns(d[k]) for k in keys}
    free = sum(n.values())
    rows = []
    start = 0
    for k in keys:
        instrument = d[k]
        first, second = [readings(r, instrument, times) for r in (A, B)]
        cost = number(instrument["weight"])
        for t, a, b in zip(times, first, second, strict=True):
            row = [Q(0)] * free
            row[start : start + n[k]] = [Q(1), t - times[0]][: n[k]]
            rows.append(Slot(k, t, tuple(row), cost, a, b))
        start += n[k]
    return rows


def domain(resolution):
    # The positive quadrant plus the tangents to h = u(1-u).
    # k=0 and k=1 give h<=u and h<=1-u.
    check(type(resolution) is int and 1 <= resolution <= 256)
    cuts = []
    for i in range(resolution + 1):
        t = Q(i, resolution)
        a, b = 1 - 2 * t, Q(-1)
        cuts.extend([((a, b, 0, 0), -t * t), ((0, 0, a, b), -t * t)])
    return cuts


def verify(rows, cuts, free, v):
    """Independent of the simplex path. Covers every column of the calendar."""
    extended = rows + [((Q(0),) * free, c, Q(0), y) for c, y in cuts]
    check(len(v.free) == free and len(v.weights) == 4 and v.scale >= 0 and min(v.weights) >= 0)
    check(all(dot(a, v.free) + dot(c, v.weights) + w * v.scale >= y for a, c, w, y in extended))
    check(all(0 <= i < len(extended) and x > 0 for i, x in v.prices.items()))
    p = v.prices
    check(all(sum(w * extended[i][0][j] for i, w in p.items()) == 0 for j in range(free)))
    check(all(sum(w * extended[i][1][j] for i, w in p.items()) <= 0 for j in range(4)))
    check(sum(w * extended[i][2] for i, w in p.items()) <= 1)
    check(sum(w * extended[i][3] for i, w in p.items()) == v.scale)


def optimum(data, resolution, saved=None):
    rows = [slot.row(sign) for slot in data for sign in (1, -1)]
    cuts = domain(resolution)
    free = len(data[0].columns)
    if saved is None:
        result = minimize(rows, free, domain=cuts)
    else:
        p = saved["linear"]
        result = Fit(
            Q(p["scale"]),
            tuple(map(Q, p["background"])),
            tuple(map(Q, p["lift"])),
            unpack(p["prices"], len(rows) + len(cuts)),
        )
    verify(rows, cuts, free, result)
    return result


def crossing(arc):
    # Every continuous signal within these bounds must attain each point
    # of the interval, even if the endpoint values move within their boxes.
    x = min(arc.a.hi, arc.b.hi)
    y = max(arc.a.lo, arc.b.lo)
    return [str(x), str(y)] if x <= y else []


def triple(data, labels):
    if len(data) != 3 or data[0].time + data[2].time != 2 * data[1].time:
        return {}
    weights = {0: Q(-1, 2), 1: Q(1), 2: Q(-1, 2)}
    report = {}
    for attr, k in zip(("left", "right"), labels, strict=True):
        z = contrast([getattr(d, attr) for d in data], weights)
        report[k] = {
            "ends": [z.a.record(), z.b.record()],
            "range": z.extrema()[0].record(),
            "guaranteed": crossing(z),
        }
    pair = [report[k]["guaranteed"] for k in labels]
    result = {"families": report, "common": []}
    if all(pair):
        l = max(Q(r[0]) for r in pair)
        h = min(Q(r[1]) for r in pair)
        if l <= h:
            result["common"] = [str(l), str(h)]
    return result


def summarize(data, labels, fit):
    weights = {
        i: fit.prices.get(2 * i, Q(0)) - fit.prices.get(2 * i + 1, Q(0)) for i in range(len(data))
    }
    weights = {i: w for i, w in weights.items() if w}
    cost = sum((abs(w) * data[i].cost for i, w in weights.items()), Q(0))
    check(
        cost <= 1
        and all(
            sum(w * data[i].columns[j] for i, w in weights.items()) == 0
            for j in range(len(fit.free))
        )
    )
    profile = {}
    bounds = []
    for k, attr in zip(labels, ("left", "right"), strict=True):
        v = contrast([getattr(row, attr) for row in data], weights)
        t, where = v.extrema()
        bounds.append(t)
        profile[k] = {
            "arc": v.record(),
            "interval": t.record(),
            "extrema_at": list(map(str, where)),
        }
    gap = bounds[0].lo - bounds[1].hi
    check(gap >= fit.scale)
    lower = gap / (2 * cost) if cost else Q(0)
    # A single genuine parameter in each family suffices to upper-bound
    # the worst-case guarantee of *any* test on this entire calendar.
    u, _, v, _ = fit.weights
    worst = []
    for i, row in enumerate(data):
        z = row.at(u, v)
        offset = dot(row.columns, fit.free)
        worst.append((max(z.hi - offset, offset - z.lo) / (2 * row.cost), i))
    upper, i = max(worst)
    check(0 <= lower <= upper)
    result = {
        "count": len(data),
        "labels": labels,
        "linear": {
            "scale": str(fit.scale),
            "background": list(map(str, fit.free)),
            "lift": list(map(str, fit.weights)),
            "prices": pack(fit.prices),
        },
        "cost": str(cost),
        "contrast": profile,
        "gap": str(gap),
        "halfwidth": [str(lower), str(upper)],
        "witness_pair": {"at": [str(u), str(v)], "worst_row": i},
        "observations": [
            {
                "row": i,
                "instrument": data[i].key,
                "time": str(data[i].time),
                "weight": str(w),
                "left": data[i].left.record(),
                "right": data[i].right.record(),
            }
            for i, w in weights.items()
        ],
    }
    for k in sorted({d.key for d in data}):
        t = triple([d for d in data if d.key == k], labels)
        if t:
            result.setdefault("triple", {})[k] = t
    return result


def opening(plan, rows):
    expected = plan["observations"]
    check(expected and isinstance(rows, list) and len(rows) == len(expected))
    center = error = Q(0)
    for r, p in zip(rows, expected, strict=True):
        check(
            isinstance(r, list)
            and len(r) == 4
            and r[0] == p["instrument"]
            and number(r[1]) == Q(p["time"])
        )
        x, y = map(number, r[2:])
        check(y >= 0)
        w = Q(p["weight"])
        center += x * w
        error += y * abs(w)
    value = Box(center - error, center + error)
    accepted = []
    for k in plan["labels"]:
        x, y = map(Q, plan["contrast"][k]["interval"])
        if x <= value.hi and value.lo <= y:
            accepted.append(k)
    return {"interval": value.record(), "consistent": accepted}
