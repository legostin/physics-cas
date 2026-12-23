"""Interval observations for single-index laws with shared source weights."""

from dataclasses import dataclass, replace
from itertools import combinations

from .bridge_models import num
from .expressions import symbols
from .implicit_models import interval
from .scaling_laws import integer

# Twice the lower and upper secant slopes on logarithmic axes.
SHAPES = {
    "monotone": (0, None),
    "sublinear": (0, 2),
    "transition": (1, 2),
    "root": (1, 1),
    "linear": (2, 2),
}


def check(ok, message="Проверьте данные index"):
    if not ok:
        raise ValueError(message)


def pair(v):
    if not isinstance(v, list):
        v = [v, v]
    check(len(v) == 2)
    l, h = map(num, v)
    check(l <= h)
    return l, h


@dataclass(frozen=True)
class Row:
    name: str
    group: str
    left: tuple
    right: tuple
    lo: object
    hi: object


@dataclass(frozen=True)
class Problem:
    features: tuple
    bounds: dict
    shapes: tuple
    optional: tuple
    train: tuple
    probes: tuple
    opened: tuple
    calibration: dict
    depth: int
    minimize: str | None
    rounds: int

    def supports(self):
        for n in range(len(self.optional) + 1):
            for combo in combinations(self.optional, n):
                yield tuple(x for x in self.features if x not in self.optional or x in combo)


def read(spec):
    fields = {"features", "train"}
    check(
        isinstance(spec, dict)
        and fields
        <= set(spec)
        <= fields
        | {
            "shapes",
            "ratios",
            "optional",
            "probes",
            "opened",
            "calibration",
            "depth",
            "minimize",
            "rounds",
        }
    )
    names = spec["features"]
    symbols(names)
    check(1 <= len(names) <= 12)
    opt = spec.get("optional", [])
    symbols(opt)
    check(set(opt) <= set(names[1:]) and len(opt) <= 6)
    shapes = spec.get("shapes", list(SHAPES))
    symbols(shapes)
    check(shapes and set(shapes) <= set(SHAPES))
    raw = spec.get("ratios", {})
    check(isinstance(raw, dict) and set(raw) <= set(names[1:]))
    bounds = {k: pair(raw[k]) for k in names if k in raw}
    check(all(l >= 0 for l, h in bounds.values()))
    seen = set()

    def rows(items):
        check(isinstance(items, list))
        out = []
        for item in items:
            check(isinstance(item, list) and len(item) == 3 + len(names))
            name, group, *x, y = item
            symbols([name])
            symbols([group])
            check(name not in seen)
            seen.add(name)
            left, right = zip(*(pair(v) for v in x), strict=True)
            b = interval(y)
            out.append(Row(name, group, left, right, b.lo, b.hi))
        return tuple(out)

    train = rows(spec["train"])
    probes = rows(spec.get("probes", []))
    check(2 <= len(train) <= 2048 and len(probes) <= 128)
    check({r.group for r in probes} <= {r.group for r in train})
    opened = []
    if "opened" in spec:
        data = spec["opened"]
        check(probes and isinstance(data, dict) and set(data) == {r.name for r in probes})
        for r in probes:
            b = interval(data[r.name])
            check(r.lo <= b.lo <= b.hi <= r.hi, "Показание вне заданного окна")
            opened.append(replace(r, lo=b.lo, hi=b.hi))
    calibration = {}
    if "calibration" in spec:
        gains = spec["calibration"]
        check(
            isinstance(gains, dict) and set(gains) == {r.group for r in train} and len(gains) <= 32
        )
        for g in sorted(gains):
            v = interval(gains[g])
            calibration[g] = (v.lo, v.hi)
    check(calibration or "depth" not in spec)
    depth = integer(spec, "depth", 3, 0, 7)
    minimize = spec.get("minimize")
    if "minimize" in spec:
        check(isinstance(minimize, str) and minimize in bounds and minimize not in opt)
    check(minimize or "rounds" not in spec)
    rounds = integer(spec, "rounds", 16, 1, 32)
    return Problem(
        tuple(names),
        bounds,
        tuple(shapes),
        tuple(opt),
        train,
        probes,
        tuple(opened),
        calibration,
        depth,
        minimize,
        rounds,
    )
