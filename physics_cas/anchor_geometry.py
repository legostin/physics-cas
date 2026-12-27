"""A pointwise radial-force bound including modes with zero background."""

from fractions import Fraction as Q
from itertools import product

from .binary_forms import spectrum
from .contrast import dot
from .mirror_bounds import position
from .mirror_models import parse
from .reciprocity_modes import assignments


def check(ok, reason="Проверьте постановку задачи anchor"):
    if not ok:
        raise ValueError(reason)


def spectators(n):
    # Independent reversal of the dormant coordinate flips both factors.
    return [p for p in product((-1, 0, 1), repeat=n) if p <= tuple(-x for x in p)]


def compile_model(spec, pair):
    check(
        isinstance(spec, dict)
        and isinstance(spec.get("source"), str)
        and not {"opened", "select"} & spec.keys()
    )
    p = parse(spec)
    check(
        len(p.sectors) <= 3
        and isinstance(pair, str)
        and pair in p.pairs
        and 2 in spec["sizes"]
        and 1 in spec.get("rules", [-1, 0, 1])
        and set(spec.get("required", ["volume", *p.sectors])) == {"volume", *p.sectors}
    )
    # The universal +x in the gradient comes exclusively from volume.
    check(
        all(c[-1][0] == 0 and all(row[0] == -Q(1, 2) for row in c[:-1]) for c in p.corners),
        "Нужен общий градиент объёма без дополнительного вклада",
    )
    return p


def charges(p, pair, signs):
    i, j = p.pairs[pair]

    def values(c):
        s = c[p.source][1:]
        d = tuple(a - b for a, b in zip(c[i][1:], c[j][1:], strict=True))
        return s, d, c[-1][1:]

    rows = [values(c) for c in p.corners]
    ds = [dot(d, signs) for _, d, _ in rows]
    bs = [dot(s, signs) for s, _, _ in rows]
    e = [dot(w, signs) for _, _, w in rows]
    main = [(1, [(1, b) for b in bs], [(0, d) for d in ds])]
    main.append((1, [(b, 1) for b in bs], [(d, 0) for d in ds]))

    def dormant(axis):
        other = tuple(x * y for x, y in zip(axis, signs, strict=True))
        return tuple([(dot(r[t], axis), dot(r[t], other)) for r in rows] for t in (0, 1))

    return main, max(map(abs, e)), dormant


def family(p, pair, signs, count):
    main, norm, dormant = charges(p, pair, signs)
    intervals = []
    attains = []
    for axis in spectators(len(signs)) if count else [(0,) * len(signs)]:
        terms = [*main, (count, *dormant(axis))]
        low, high, ends = spectrum(len(p.parameters), terms)
        intervals.append((low, high))
        for i, m in enumerate(ends):
            x, y = m.witness()
            attains.append((m.value(x, y), i, axis, x, y))
    value, i, axis, x, y = min(attains)
    lower = min(a for a, _ in intervals)
    upper = max(b for _, b in intervals)
    check(lower <= value <= upper)
    return {
        "lower": str(lower),
        "upper": str(upper),
        "norm": str(norm),
        "types": len(intervals),
        "controls_per_type": 5 ** len(p.parameters),
        "sample": {
            "ratio": str(value),
            "parameters": {k: str(v) for k, v in position(p, i).items()},
            "axis": list(axis),
            "direction": [str(x), str(y)],
        },
    }


def generate(spec, pair, count):
    check(type(count) is int and 0 <= count <= 10**6)
    p = compile_model(spec, pair)
    _, _, profiles = assignments(p.sectors, spec.get("rules", [-1, 0, 1]))
    # At fixed (x,y) and parameters, a sum of count terms cannot be
    # smaller than count copies of its minimum or larger than count
    # copies of its maximum. Include the zero type for unused slots.
    rows = {
        "mix" + "".join("P" if t > 0 else "N" for t in s): family(p, pair, s, count)
        for s in sorted(profiles)
    }
    low = min(Q(v["lower"]) for v in rows.values())
    high = max(Q(v["upper"]) for v in rows.values())
    norm = max(Q(v["norm"]) for v in rows.values())
    sample = min(Q(v["sample"]["ratio"]) for v in rows.values())
    return {
        "source": spec["source"],
        "pair": pair,
        "dormant": count,
        "sectors": list(p.sectors),
        "profiles": rows,
        "lower": str(low),
        "upper": str(high),
        "norm": str(norm),
        "sample": str(sample),
        "status": "positive" if low > 0 else "counterexample" if sample <= 0 else "unresolved",
    }
