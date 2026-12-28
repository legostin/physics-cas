"""Independent tree traversal, margins, angle geometry and integer determinants for 081."""

from dataclasses import replace
from fractions import Fraction as Q
from functools import lru_cache
from itertools import pairwise, product

from physics_cas.mixing_cover import TAU_HI, TAU_LO, check
from physics_cas.predict_cover import setup, unpack

from .mixing_audit import integral, minors


def pi_bounds():
    def arctan(x):
        # Alternating upper and lower partial sums in Machin's identity.
        a = sum(Q((-1) ** j, x ** (2 * j + 1) * (2 * j + 1)) for j in range(21))
        return a - Q(1, x**43 * 43), a

    a, b = arctan(5)
    c, d = arctan(239)
    check(TAU_LO < 32 * a - 8 * d < 32 * b - 8 * c < TAU_HI)


def angles(n):
    # Independent tangent intersections. Every successive pair lies on
    # one common supporting line and the rays have strictly ordered slopes.
    v = [(-1, 0, 1), *integral(n), (1, 0, 1)]
    for j, (left, right) in enumerate(pairwise(v)):
        t = Q(2 * j, n) - 1
        check((2 * t) ** 2 + (1 - t * t) ** 2 == (1 + t * t) ** 2)
        for x, y, z in (left, right):
            check(z > 0 and y >= 0 and 2 * t * x + (1 - t * t) * y == (1 + t * t) * z)
        check(left[0] * right[1] < right[0] * left[1])
    return v


def check_cover(report):
    pi_bounds()
    spec = report["input"]
    p, _, _ = setup(spec)
    n = len(p.source)
    proof = unpack(spec["certificate"], n + len(p.target))
    dirs = angles(proof["sides"])
    r = p.box[3] / p.box[0]
    B = p.energy * (r + 1 / r) / 2
    use = [0] * len(proof["weights"])
    ws = [tuple(w) for w in proof["weights"]]
    tree = iter(proof["tree"])
    volume = Q(0)
    total = sharp = ordinary = 0

    def margins(cut, source, ids=()):
        a, b = cut.weights[:n], cut.weights[n:]
        check(sum(a) == sum(b) == 0)
        check(not sum(t * w for t, w in zip(cut.times[:n], a, strict=True)))
        value = 0
        calibration = {}
        for i, (row, t, w) in enumerate(
            zip((*source, *p.target), cut.times, cut.weights, strict=True)
        ):
            check(w * row.side >= 0)
            if i < n:
                calibration[row.group] = calibration.get(row.group, 0) + w
            loss = row.width * (p.speed if i < n else p.rate)
            if i in ids:
                check(abs(t - row.t) == row.width)
                loss = B * row.width * row.width / 2
            else:
                check(t == row.t)
            value += w * row.y - abs(w) * loss
        credit = sum(map(abs, calibration.values())) / Q(2)
        check(not credit or p.jump is not None)
        check(value - credit * (p.jump or 0) == cut.bound > 0)

    @lru_cache(maxsize=2048)
    def raw(idx, rows):
        c = p.make(ws[idx], rows)
        margins(c, rows)
        return c

    @lru_cache(maxsize=256)
    def relaxed(idx, rows):
        c = raw(idx, rows)
        parts = replace(p, source=rows).refine(c, proof["refine"])
        check(parts)
        selected = [i for i, t in enumerate(rows) if any(k.times[i] != t.t for k in parts)]
        seen = set()
        for k in parts:
            margins(k, rows, selected)
            seen.add(tuple(1 if k.times[i] > rows[i].t else -1 for i in selected))
        check(seen == set(product((-1, 1), repeat=len(selected))) and len(seen) == len(parts))
        return parts

    def walk(box, lo, hi, rows, mass):
        nonlocal volume, total, sharp, ordinary
        code = next(tree)
        if code in (-1, -2):
            i = -2 * (code + 1)
            mid = (box[i] + box[i + 1]) / 2
            for j in (i + 1, i):
                child = (*box[:j], mid, *box[j + 1 :])
                walk(child, lo, hi, rows, mass)
        elif code == -3:
            mid = (lo + hi) // 2
            check(lo < mid < hi)
            walk(box, lo, mid, rows, mass)
            walk(box, mid, hi, rows, mass)
        elif code < 0:
            i = -code - 4
            item = rows[i]
            l, r = item.t - item.width, item.t + item.width
            check(l < r)
            for a, b in ((l, item.t), (item.t, r)):
                row = replace(item, t=(a + b) / 2, width=(b - a) / 2)
                walk(box, lo, hi, (*rows[:i], row, *rows[i + 1 :]), mass / 2)
        else:
            use[code] += 1
            volume += (box[1] - box[0]) * (box[3] - box[2]) * (hi - lo) * mass
            candidates = [raw(code, rows)]
            for step in (0, 1):
                try:
                    for cut in candidates:
                        sparse = [(t, w) for t, w in zip(cut.times, cut.weights, strict=True) if w]
                        ts, coeff = zip(*sparse, strict=True)
                        minors(
                            replace(cut, times=ts, weights=coeff),
                            box,
                            proof["sides"],
                            p.energy,
                            sector=dirs[lo : hi + 1],
                        )
                except ValueError:
                    if step or not proof["refine"]:
                        raise
                    candidates = relaxed(code, rows)
                else:
                    total += 4 * (hi - lo + 1) * len(candidates)
                    ordinary += 1 - step
                    sharp += step
                    break

    walk(p.box, 0, len(dirs) - 1, p.source, Q(1))
    a, b, c, d = p.box
    check(next(tree, None) is None and volume == (b - a) * (d - c) * (len(dirs) - 1))
    out = report["cover"]
    check(out["matrices"] == total and use == out["uses"] and min(use) > 0)
    check(out["refined"] == sharp and out["direct"] == ordinary)
    return {
        "frequency_area": str((b - a) * (d - c)),
        "triangles": len(dirs) - 1,
        "leaves": sum(use),
        "matrices": total,
        "minors": 4 * total,
        "refined": sharp,
        "with_target": out["with_target"],
        "time_splits": out["time_splits"],
        "angle_splits": out["angle_splits"],
    }
