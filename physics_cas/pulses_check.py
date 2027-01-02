"""Independent exact checks of the common polynomial and root list."""

from fractions import Fraction as Q
from math import comb

from .pulses import check, parse
from .rosen_plan import evaluate


def clean(row):
    while len(row) > 1 and row[-1] == 0:
        row.pop()
    return row


def multiply(a, b):
    r = [Q(0)] * (len(a) + len(b) - 1)
    for i, c in enumerate(a):
        for j, d in enumerate(b):
            r[i + j] += c * d
    return clean(r)


def add(a, b):
    from itertools import zip_longest

    return clean([x + y for x, y in zip_longest(a, b, fillvalue=0)])


def decode(data):
    check(type(data) is list and data)
    a = list(map(Q, data))
    check(len(a) == 1 or a[-1])
    return a


def u(n):
    """Closed binomial formula independent of the matrix recurrence."""
    if n == 0:
        return [0]
    a = [0] * n
    for j in range((n + 1) // 2):
        a[n - 1 - 2 * j] = (-1) ** j * comb(n - 1 - j, j)
    return a


def angles(jobs):
    """j/n in (0,1) represents a trace 2 cos(pi j/n)."""
    common = None
    for n, e in jobs:
        valid = {Q(j, n) for j in range(1, n) if (-1) ** j == e}
        common = valid if common is None else common & valid
    return sorted(common, reverse=True)


def verify_one(z, jobs, digits):
    check(z["conditions"] == jobs)
    eq = []
    for n, s in jobs:
        eq.extend([u(n), add([-k for k in u(n - 1)], [-s])])
    check(eq == [decode(q) for q in z["equations"]])
    g = decode(z["common"])
    check(g[-1] == 1 and evaluate(g, 2) != 0)
    val = [0]
    for f, coeff, factor in zip(eq, z["combination"], z["factors"], strict=True):
        check(multiply(g, decode(factor)) == f)
        val = add(val, multiply(f, decode(coeff)))
    check(val == g)
    check(len(z["traces"]) == len(angles(jobs)) == len(g) - 1)
    prev = -2
    for row in z["traces"]:
        l, r = map(Q, row)
        check(prev < l <= r < 2 and r - l <= Q(1, 10**digits))
        a, b = evaluate(g, l), evaluate(g, r)
        check((l == r and a == 0) or (l < r and a * b < 0))
        prev = r


def verify(result):
    base, tries, target, digits = parse(result["input"])
    records = result["search"]
    check(result["trace_domain"] == ["-2", "2"])
    check(records and len(records) <= (len(tries) or 1))
    for i, r in enumerate(records):
        jobs = base + ([[tries[i], target]] if tries else [])
        verify_one(r, jobs, digits)
        if i + 1 < len(records):
            check(not r["traces"])
    count = len(records[-1]["traces"])
    check(count == result["count"])
    check(result["status"] == ("possible" if count else "excluded"))
    if tries:
        check(count or len(records) == len(tries))
        check(result["first"] == (tries[len(records) - 1] if count else None))
    if result["input"]["mode"] == "waves":
        check(result["first"] == 2 and result["wave"]["cells"] == 4)
        wave = result["wave"]
        check(wave["transverse"] == "-I" and wave["delta_v"] == "2*m")
        check(
            wave["mixing_range"] == "[-1,1]" and wave["scale_range"] == "(pi^2/16,48] for plateau"
        )
        check(wave["normalization"] == "du/dlambda=1, norm=-m")
        check(wave["internal"] == "R^Y_uYu / R^X_uXu = r at u=1/2")
        check(wave["closed_error_Ruu_for_extremes"] == "pi^2/16 for plateau")
