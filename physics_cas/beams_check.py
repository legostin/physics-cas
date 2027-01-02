"""Check placement by endpoint subdivision and an independent order statistic."""

from fractions import Fraction as Q
from itertools import pairwise

from .beams import check, parse


def gaps(windows):
    points = sorted({Q(0), Q(4)} | {q for row in windows for q in row})
    return [(a, b) for a, b in pairwise(points) if not any(l <= a and b <= u for l, u in windows)]


def pairs(items):
    return [(Q(a), Q(b)) for a, b in items]


def verify(r):
    params = parse(r["input"])
    if r["input"]["mode"] == "design":
        e, rate = params
        n = Q(r["rate"])
        check(Q(r["epsilon"]) == e and Q(r["edge"]) == 34 + 2 * e**2)
        k = r["first_integer"]
        check(type(k) is int and k - 1 <= 34 + 2 * e * e < k)
        check(n == (k if rate is None else rate))
        lo = Q(r["budget_lower_closed"])
        hi = Q(r["budget_upper_open"])
        check(lo > 0 and hi > 0 and lo * (n - 2) == 2 and hi * (16 + e * e) == 1)
        valid = lo < hi
        check(r["status"] == ("certified" if valid else "unresolved"))
        check(r["tuning"] == (["0", str(lo)] if valid else None))
        return
    windows, k = params
    check(r["slab"] == ["0", "4"])
    holes = gaps(windows)
    check(holes == pairs(r["missed"]))
    x = list(map(Q, r["selected"]))
    check(len(x) == (k if holes else 0))
    check(sorted(set(x)) == x)
    check(all(any(a < t < b for a, b in holes) for t in x))
    parts = r["subdivisions"]
    check(all(type(n) is int for n in parts))
    check(parts == [1 + sum(a < t < b for t in x) for a, b in holes])
    for (a, b), n in zip(holes, parts, strict=True):
        check(all(a + j * (b - a) / n in x for j in range(1, n)))
    all_windows = windows + [(t, t) for t in x]
    remaining = gaps(all_windows)
    w = Q(r["max_gap"])
    check(w == max((b - a for a, b in remaining), default=0))
    check(r["status"] == ("blind" if holes else "covered"))
    pack = pairs(r["packing"])
    if holes:
        order = sorted(((b - a) / i for a, b in holes for i in range(1, k + 2)), reverse=True)
        check(w == order[k])
        check(len(pack) == k + 1)
        a, b = map(Q, r["witness"])
        check((a, b) in remaining and b - a == w)
    else:
        check(not pack and r["witness"] is None)
    end = Q(0)
    for a, b in pack:
        check(end <= a < b <= 4 and b - a == w)
        check(any(l <= a and b <= u for l, u in holes))
        end = b
    end = Q(0)
    for a, b in pairs(r["chain"]):
        check((a, b) in all_windows and a <= end + w and end < b)
        end = b
    check(4 <= end + w)
