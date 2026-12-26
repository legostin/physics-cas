"""Reflection-invariant radial trajectories and mixed gauge sectors at second order."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import factorial, prod

from .contrast import dot
from .expressions import symbols
from .levels_models import difference, interval, number, pair
from .origin_models import tangent


def check(condition, reason="Проверьте постановку задачи mirror"):
    if not condition:
        raise ValueError(reason)


def label(axis):
    return "p" + "_".join(str(i).replace("-", "n") for i in axis)


def choices(tracks):
    """0 selects neither circle, ±1 selects one of them and 2 both."""
    groups = {}
    for sel in product((0, 1, -1, 2), repeat=len(tracks)):
        p = sum(x for x in sel if x != 2)
        term = sum(abs(x) * r for x, r in zip(sel, tracks, strict=True))
        groups.setdefault(p**2 - term, []).append(sel)
    return groups


def generate(sizes, rules, sectors, selected=None):
    catalogue = Counter()
    witness = {}
    for n in sizes:
        for tracks in combinations_with_replacement(rules, n):
            weight = factorial(n) // prod(factorial(k) for k in Counter(tracks).values())
            groups = choices(tracks)
            for v in product(groups, repeat=len(sectors)):
                axis = (n, -2 * sum(tracks), *v)
                catalogue[axis] += weight * prod(len(groups[j]) for j in v)
                if axis not in witness and (selected is None or label(axis) in selected):
                    witness[axis] = {
                        "tracks": list(tracks),
                        "wrapping": {
                            k: list(groups[j][0]) for k, j in zip(sectors, v, strict=True)
                        },
                    }
    return catalogue, witness


def subset(data, keys):
    check(isinstance(data, dict) and data and data.keys() <= keys)


def dimension(raw, allowed):
    check(isinstance(raw, list) and raw and all(type(x) is int and x in allowed for x in raw))
    check(len(set(raw)) == len(raw))
    return tuple(sorted(raw))


def slope_matrix(spec, sectors, fields):
    subset(spec, set(fields))
    return tuple(tangent({k: spec.get(k, "0") for k in fields}, sectors).values())


def body_matrix(spec, bodies, fields):
    subset(spec, set(bodies))
    out = []
    for k in bodies:
        raw = spec.get(k, {})
        check(isinstance(raw, dict) and raw.keys() <= set(fields))
        out.append(tuple(number(raw.get(i, 0)) for i in fields))
    return tuple(out)


@dataclass(frozen=True)
class Problem:
    sectors: tuple
    bodies: tuple
    axes: tuple
    catalogue: Counter
    witness: dict
    parameters: dict
    corners: tuple
    nominal: tuple
    pairs: dict
    source: int
    opened: dict

    def describe(self, axis):
        n, v, *l = axis
        return {
            "id": label(axis),
            "pairs": n,
            "volume": v,
            "sectors": dict(zip(self.sectors, l, strict=True)),
            "multiplicity": self.catalogue[axis],
            **self.witness[axis],
        }

    def signals(self, axis, rows):
        v = axis[1:]
        return tuple(dot(v, row) / axis[0] for row in rows)


def parse(spec):
    required = {"sizes", "sectors", "slopes", "bodies", "source", "variation", "pairs"}
    check(
        isinstance(spec, dict)
        and required
        <= spec.keys()
        <= required | {"rules", "required", "select", "parameters", "opened"}
    )
    sizes = dimension(spec["sizes"], range(1, 7))
    rules = dimension(spec.get("rules", [-1, 0, 1]), [-1, 0, 1])
    for k in ("slopes", "bodies", "pairs", "parameters"):
        d = spec.get(k, {})
        check(isinstance(d, dict))
        symbols(list(d))
    fields = tuple(sorted(spec["slopes"]))
    bodies = tuple(sorted(spec["bodies"]))
    check(1 <= len(fields) <= 12 and 2 <= len(bodies) <= 24 and 1 <= len(spec["pairs"]) <= 160)
    check(spec["variation"] in fields)
    if isinstance(spec["source"], list):
        first, other = (bodies.index(v) for v in pair(spec["source"], bodies))
        src = len(bodies)
    else:
        check(spec["source"] in bodies)
        src = bodies.index(spec["source"])
    variation = fields.index(spec["variation"])
    sectors = spec["sectors"]
    check(isinstance(sectors, list) and 1 <= len(sectors) <= 4)
    names = ["volume", *sectors]
    symbols(names)
    active = spec.get("required", names)
    symbols(active)
    check(set(active) <= set(names))
    slots = tuple(names.index(k) + 1 for k in active)
    # Avoid forming a vast cartesian product before the catalogue is filtered.
    total = sum(
        len(choices(t)) ** len(sectors)
        for n in sizes
        for t in combinations_with_replacement(rules, n)
    )
    selected = spec.get("select")
    if selected is not None:
        check(
            isinstance(selected, list)
            and 1 <= len(selected) <= 64
            and all(isinstance(x, str) for x in selected)
            and len(set(selected)) == len(selected)
        )
    check(total <= (100000 if selected else 60000), "Слишком много профилей")
    catalogue, witness = generate(sizes, rules, sectors, set(selected) if selected else None)
    axes = tuple(
        a
        for a in sorted(catalogue)
        if all(a[j] for j in slots) and (selected is None or label(a) in selected)
    )
    check(axes and (selected is None or len(axes) == len(selected)), "Нет выбранных профилей")
    check(len(axes) * len(spec["pairs"]) <= 500000, "Слишком много сравнений")
    slopes = slope_matrix(spec["slopes"], sectors, fields)
    weights = body_matrix(spec["bodies"], bodies, fields)
    params = {}
    patches = []
    for k, cfg in sorted(spec.get("parameters", {}).items()):
        check(isinstance(cfg, dict) and set(cfg) in ({"range", "slopes"}, {"range", "bodies"}))
        lo, hi = interval(cfg["range"])
        check(lo <= 0 <= hi and lo < hi)
        params[k] = (lo, hi)
        if "slopes" in cfg:
            patches.append((True, slope_matrix(cfg["slopes"], sectors, fields)))
        else:
            patches.append((False, body_matrix(cfg["bodies"], bodies, fields)))
    check(len(params) <= 3)

    def compile_at(point):
        def compose(is_slope, x):
            return tuple(
                tuple(
                    v
                    + sum(
                        t * m[i][j]
                        for (kind, m), t in zip(patches, point, strict=True)
                        if kind == is_slope
                    )
                    for j, v in enumerate(row)
                )
                for i, row in enumerate(x)
            )

        s = compose(True, slopes)
        w = compose(False, weights)
        rows = []
        for row in w:
            b = [dot(row, c) for c in zip(*s, strict=True)]
            b[0] -= Q(1, 2)
            rows.append(tuple(b))
        if src == len(bodies):
            rows.append(difference(rows[first], rows[other]))
        return (*rows, s[variation])

    nominal = compile_at((0,) * len(params))
    corners = tuple(compile_at(x) for x in product(*params.values()))
    pairs = {
        k: tuple(bodies.index(v) for v in pair(row, bodies))
        for k, row in sorted(spec["pairs"].items())
    }
    opened = {}
    if "opened" in spec:
        args = spec["opened"]
        check(isinstance(args, dict) and args.keys() == {"minimum", "limits"})
        minimum = number(args["minimum"])
        check(minimum > 0)
        subset(args["limits"], set(pairs))
        for k, v in sorted(args["limits"].items()):
            bound = number(v)
            check(bound >= 0)
            opened[k] = bound / minimum
    return Problem(
        tuple(sectors),
        bodies,
        axes,
        catalogue,
        witness,
        params,
        corners,
        nominal,
        pairs,
        src,
        opened,
    )
