"""Audit compiled interval decisions without fitting or root search."""

from bisect import bisect_left
from fractions import Fraction as Q
from itertools import combinations
from math import prod

from .lab import encode
from .scaling_laws import generate, read
from .scaling_search import FORMAT


def check(v):
    if not v:
        raise ValueError("Не подтверждён сертификат scaling")


def inverse(law, x, y):
    u = y**law.k
    if law.n:
        u -= x[law.base] ** law.n * y ** (law.k - law.n)
    return u / prod(q**a for q, a in zip(x, law.powers, strict=True))


def corner(law, row, j):
    return [pair[j if a >= 0 else 1 - j] for pair, a in zip(row.x, law.powers, strict=True)]


def interval(law, row, factor):
    return (
        max(Q(0), inverse(law, corner(law, row, 1), row.y[0] / factor)),
        inverse(law, corner(law, row, 0), row.y[1] * factor),
    )


def maximum(intervals):
    ends = sorted(b for a, b in intervals if a <= b)
    starts = sorted(a for a, b in intervals if a <= b)
    return max((i + 1 - bisect_left(ends, v) for i, v in enumerate(starts)), default=0)


def verify_fit(laws, rows, factor, record):
    ok = {}
    conflicts = []
    refused = set()
    for i, law in enumerate(laws):
        bands = [interval(law, r, factor) for r in rows]
        l = max(a for a, _ in bands)
        h = min(b for _, b in bands)
        key = str(i)
        if l <= h:
            ok[key] = [str(l), str(h)]
            continue
        refused.add(key)
        x, y = record["rejected"][key]
        check(all(type(z) is int and 0 <= z < len(rows) for z in (x, y)))
        check(bands[x][0] > bands[y][1])
        count, c = record["consensus"][key]
        check(count == maximum(bands))
        if count:
            v = Q(c)
            check(sum(a <= v <= b for a, b in bands) == count)
        else:
            check(c is None)
        conflicts.append(bands)
    check(ok == record["ranges"] and set(record["rejected"]) == set(record["consensus"]) == refused)
    if 1 < len(rows) <= 16:
        ids = sorted(map(int, refused))
        restored = {}
        for j, r in enumerate(rows):
            restored[r.name] = [
                i
                for i, bands in zip(ids, conflicts, strict=True)
                if max(v[0] for k, v in enumerate(bands) if k != j)
                <= min(v[1] for k, v in enumerate(bands) if k != j)
            ]
        check(restored == record["restored_without"])
    else:
        check(record["restored_without"] is None)
    if len(rows) <= 16:
        names = [r.name for r in rows]
        indices = [names.index(n) for n in record["core"]]
        check(len(set(indices)) == len(indices))

        def sufficient(group):
            return all(any(a[x][0] > a[y][1] for x in group for y in group) for a in conflicts)

        check(sufficient(indices))
        # Sufficiency is monotone, so test just the preceding cardinality.
        if indices:
            check(not any(sufficient(g) for g in combinations(range(len(rows)), len(indices) - 1)))
    else:
        check(record["core"] is None)
    return {int(i): tuple(map(Q, b)) for i, b in ok.items()}


def plan(laws, current, options, margin, data):
    if len(current) < 2 or not options:
        check(data is None)
        return
    scores = {}
    check(set(data["options"]) == {r.name for r in options})
    for r in options:
        option = data["options"][r.name]
        outer = []
        inner = []
        check(set(option["bounds"]) == set(map(str, current)))
        for i, (l, h) in current.items():
            law = laws[i]
            a, b, c, d = map(Q, option["bounds"][str(i)])
            outer.append((a, d))
            inner.append((b, c))
            for j, (u, v, coefficient) in enumerate(
                ((a * margin, b * margin, l), (c / margin, d / margin, h))
            ):
                x = corner(law, r, j)
                check(0 < u <= v and (not law.n or x[law.base] <= u))
                check(inverse(law, x, u) <= coefficient <= inverse(law, x, v))
                check((v - u) * 2**36 <= u)
        hi = maximum(outer)
        pairs = sum(b < c or d < a for (a, b), (c, d) in combinations(outer, 2))
        check(option["worst"] == [max(1, maximum(inner)), hi] and option["disjoint"] == pairs)
        scores[r.name] = (hi, -pairs, r.name)
    selected = min(scores, key=scores.get)
    check(data["selected"] == selected)
    check(
        data["minimax"]
        == all(
            scores[selected][0] <= v["worst"][0]
            for k, v in data["options"].items()
            if k != selected
        )
    )


def audit(report):
    check(report["format"] == FORMAT)
    p = read(report["input"])
    laws = generate(p)
    check(report["laws"] == [law.describe(p.variables) for law in laws])
    rows = list(p.train)
    pool = {r.name: r for r in p.pool}
    check(len(report["tests"]) == len(pool))
    if pool:
        kept = verify_fit(laws, rows, p.factor, report["train"])
        for t in report["tests"]:
            plan(laws, kept, pool.values(), p.factor * p.error, t["plan"])
            name = t["opened"]
            check(name == (t["plan"]["selected"] if t["plan"] else min(pool)))
            r = pool.pop(name)
            rows.append(r)
            result = {}
            for i, (a, b) in kept.items():
                l, h = interval(laws[i], r, p.factor)
                if max(a, l) <= min(b, h):
                    result[i] = (max(a, l), min(b, h))
            check(list(result) == t["remaining"])
            kept = result
    else:
        check(report["train"] is None)
    final = verify_fit(laws, rows, p.factor, report["all"])
    if p.pool:
        check(kept == final)
    plan(laws, final, p.probes, p.factor * p.error, report["next"])
    verify_threshold(report["threshold"], laws, range(len(laws)), p, rows)
    if len(p.variables) == 2:
        groups = {}
        for i, item in enumerate(report["laws"]):
            groups.setdefault(",".join(item["slopes"]), []).append(i)
        check(set(groups) == set(report["asymptotes"]))
        for name, ids in groups.items():
            detail = report["asymptotes"][name]
            check(detail["ids"] == ids)
            verify_threshold(detail["threshold"], laws, ids, p, rows)
    else:
        check("asymptotes" not in report)
    if "sample_text" in report:
        from .scaling_sample import sample

        check(encode(sample(report["sample_text"], p, laws, final)) == encode(report["sample"]))
    else:
        check("sample" not in report)
    return report


def verify_threshold(t, laws, ids, p, rows):
    high = Q(t["through"])
    check(type(t["id"]) is int and t["id"] in ids)
    ranges = [interval(laws[t["id"]], r, high) for r in rows]
    l, h = map(Q, t["range"])
    check(high >= 1 and max(a for a, _ in ranges) == l <= h == min(b for _, b in ranges))
    if high > 1:
        low = Q(t["fails"])
        check(1 <= low < high and (high - low) * 2**p.bits <= low)
        check(set(t["rejected"]) == set(map(str, ids)))
        for i in ids:
            law = laws[i]
            a, b = t["rejected"][str(i)]
            check(all(type(z) is int and 0 <= z < len(rows) for z in (a, b)))
            check(interval(law, rows[a], low)[0] > interval(law, rows[b], low)[1])
    else:
        check("fails" not in t and "rejected" not in t)
