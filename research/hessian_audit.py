"""Independent profiles and a numerical theta integral in the original field frame."""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product

from mpmath import mp

from physics_cas.casimir_shells import check

from . import exposure_inputs, pendulum_inputs

ctx = mp.clone()
ctx.dps = 116
ZERO = ctx.mpf("1e-92")
PAIRS = ((0, 0), (0, 1), (1, 1))


def val(x):
    q = Q(x)
    return ctx.mpf(q.numerator) / q.denominator


def mid(xs):
    return sum(map(val, xs)) / 2


def within(x, box):
    return val(box[0]) <= x <= val(box[1])


def phases(g):
    a, b, k = g
    for j, h in product(range(a), range(b)):
        yield Q(j, a), Q(j * k + h * a, a * b)


@lru_cache(maxsize=512)
def trig(angle):
    return ctx.cospi(2 * val(angle)), ctx.sinpi(2 * val(angle))


def jet(waves, x, y, amp):
    # Value, first field derivatives and the three second derivatives
    # in units lambda*d/dχ1 and lambda*d/dχ2.
    v = [ctx.zero] * 6
    for i, j, h, k, c in waves:
        z, t = trig((h * x + k * y) % 1)
        a = amp * val(c)
        u, w = i + j, j - i
        v[0] += a * z
        v[1] -= a * t * u
        v[2] -= a * t * w
        v[3] -= a * z * u**2
        v[4] -= a * z * u * w
        v[5] -= a * z * w**2
    return v


def profiles(blocks, l=None):
    for b in blocks:
        i, j = map(Q, b.get("shift", [0, 0]))
        a, d = map(val, b["square"])
        amp = ctx.sqrt(a) if l is None else l ** b["weight"] * ctx.sqrt(a - d * l * l)
        yield [jet(b["waves"], x + i, y + j, amp) for x, y in phases(b["scheme"])]


def moment(rows, k):
    return sum(
        k * (v[0] ** (k - 1) * v[4] + ((k - 1) * v[0] ** (k - 2) * v[1] * v[2] if k >= 2 else 0))
        for v in rows
    )


def first(rows):
    return next((k for k in range(1, len(rows) + 1) if abs(moment(rows, k)) > ZERO), None)


def rank_check(sets):
    """Local first and second derivatives at each coincident log radius."""
    vec = []
    for block in sets:
        classes = {}
        for v in block:
            classes.setdefault(int(ctx.nint(v[0] * 10**58)), []).append(v)
        for cl in classes.values():
            check(all(abs(sum(v[t] for v in cl)) < ZERO for t in (1, 2)))
            for t in (0, 1):
                vec.append(
                    [
                        sum((v[i + 1] * v[j + 1] if t else v[h + 3]) for v in cl)
                        for h, (i, j) in enumerate(PAIRS)
                    ]
                )
    pivots = []
    for x in vec:
        for col, v in pivots:
            x = [a - x[col] * b for a, b in zip(x, v, strict=True)]
        i = max(range(3), key=lambda j: abs(x[j]))
        if abs(x[i]) > ctx.mpf("1e-60"):
            pivots.append((i, [z / x[i] for z in x]))
    return len(pivots)


def catalogue(row, h):
    vals = list(profiles(row["blocks"]))
    active, *extra = vals
    check(first(active) is None)
    check(list(map(first, extra)) == h["block_first"])
    z = [v for block in extra for v in block]
    k = first(z)
    check(k == (h["witness"] or {}).get("power"))
    if k:
        check(
            abs(moment(z, k) - sum(val(c) * ctx.sqrt(val(a)) for c, a in h["witness"]["parts"]))
            < ZERO
        )
    nz = [x[0] ** 2 for x in z if abs(x[0]) > ZERO]
    sep = h["separation"]
    check(len(z) - len(nz) == sep["zero"])
    check(abs(1 / sum(1 / v for v in nz) - val(sep["floor"])) < ZERO)
    # At a nonzero scale, use only derivatives in groups of coincident values.
    scaled = list(profiles(row["blocks"], val("1/200")))
    check(rank_check(scaled) == h["block_rank"])
    check(rank_check([[v for s in scaled for v in s]]) == h["rank"])


@lru_cache(maxsize=4)
def grid(nodes):
    x, w = ctx.gauss_quadrature(nodes, "legendre")
    return tuple(((a + 1) * val("9/4"), b * val("9/4")) for a, b in zip(x, w, strict=True))


def logtheta(z):
    # θ(z)=Σ exp(−j²z), derivative with respect to r in z=t exp(2r).
    q = ctx.exp(-z)
    w = t = b = ctx.zero
    for j in range(1, 10):
        y = q ** (j * j)
        u = z * j * j
        w += y
        t += u * y
        b += u * u * y
    den = 1 + 2 * w
    slope = -4 * t / den
    return den, slope, 2 * slope + 8 * b / den - slope * slope


def integral(rows, nodes):
    """Split the Mellin integral at π and apply Poisson in its lower half."""
    volume = sum(v[0] for v in rows)
    p = val(len(rows) + 4) / 2
    out = [ctx.zero] * 3
    for u, w in grid(nodes):
        t = ctx.pi * ctx.exp(u)
        for sign, weight in ((1, p * u + volume), (-1, -2 * u)):
            mag = w * ctx.exp(weight)
            curvature = [ctx.zero] * 3
            for v in rows:
                theta, sl, second = logtheta(t * ctx.exp(sign * 2 * v[0]))
                mag *= theta
                for h, (i, j) in enumerate(PAIRS):
                    curvature[h] += sign * sl * v[h + 3] + second * v[i + 1] * v[j + 1]
            for h in range(3):
                out[h] += mag * curvature[h]
    return [-v / (32 * ctx.pi**4) for v in out]


def matter(g, l, D):
    x = l * l
    waves = [(1, 0, 1, 0, 2 * (D - 1)), (0, 1, 0, 1, -2 * (D + 1))]
    result = [ctx.zero] * 3
    for i, j in phases(g):
        v = jet(waves, i, j, x)
        for h, (a, b) in enumerate(PAIRS):
            result[h] -= ctx.exp(4 * x + v[0]) * (v[3 + h] + v[1 + a] * v[1 + b])
    return result


def gamma(G):
    c = 299792458
    e = val("1.602176634e-19")
    h = val("6.62607015e-34")
    return 4 * ctx.pi * val(G) * 86400**2 * e / c**2 * (e * 2 * ctx.pi / (h * c)) ** 3


def one(result, row):
    s = result["input"]["source"]
    win = result["window"]
    l = mid(win["scale"])
    H = val(s["matter_ev"])
    d = gamma(s["source"]["gravity"])
    mult = mid(s["momentum_ev"]) ** 4 * win["multiplicity"]
    rows = [v for block in profiles(row["blocks"], l) for v in block]
    previous = integral(rows, 68)
    current = integral(rows, 88)
    check(abs(current[1]) < ctx.mpf("1e-96"))
    checks = []
    for h in (0, 2):
        check(abs(previous[h] / current[h] - 1) < ctx.mpf("1e-19"))
        checks.append(current[h] * mult * d / l**2)
    check(
        all(
            within(z, t["loop"])
            for z, t in zip([*checks, checks[0] - checks[1]], win["diagonals"], strict=True)
        )
    )
    change = matter(result["scheme"], l, -6)
    a, b, c = [(u * mult + v * H**4) * d / l**2 for u, v in zip(current, change, strict=True)]
    check(within(b, win["mixed"]))
    diff = ctx.sqrt((a - c) ** 2 + 4 * b * b)
    delta = abs(2 * b / diff)
    periods = [2 * ctx.pi / ctx.sqrt((a + c + sign * diff) / 2) for sign in (1, -1)]
    for k, q in zip(("fast_days", "slow_days"), periods, strict=True):
        check(within(q, win[k]))
    check(delta <= val(win["sin2_max"]))
    return {
        k: ctx.nstr(v, 14)
        for k, v in zip(
            ("A", "B", "C", "sin2", "fast_days", "slow_days"),
            [a, b, c, delta, *periods],
            strict=True,
        )
    }


def audit(results):
    count = Counter()
    loose = 0
    cases = []
    for key in exposure_inputs.library():
        h = results["rank" + key]
        q = results[key]["rows"]
        fit = results["fit" + key]["rows"]
        check(len(fit) == len(h["rows"]) == len(q) == 64)
        check(h["counts"] == {"fixed": 24, "free": 40})
        check(h["sign"] == (1 if "flip" in key else -1))
        for x, y, z in zip(q, fit, h["rows"], strict=True):
            check(x["id"] == y["id"] == z["id"])
            check(x["dimension"] == y["dimension"] == z["dimension"])
            check(z["isolated"])
            catalogue(x, z)
            count[
                "block"
                if z["independent"]
                else "together"
                if z["protected"]
                else "degree" + str(z["witness"]["power"])
            ] += 1
            cases.append(Q(z["separation"]["floor"]))
        for d in (5, 6, 7):
            for j in ("1/200", "1/100000000", "1/10000"):
                l = val(j)
                g = gamma(h["input"]["source"]["gravity"])
                b = 2 * g * matter(h["scheme"], l, d * h["sign"])[1] / l**10
                check(within(b * h["sign"], h["law"]["coefficient"]))
                loose += 1
    check(count == {"block": 176, "together": 16, "degree3": 128, "degree4": 32, "degree5": 160})
    check(results["independent"]["counts"] == {"fixed": 22, "free": 42})
    check(results["below"]["example"]["excluded"] is False)
    check(results["above"]["example"]["excluded"] is True)
    check(results["quiet"]["example"]["fast_days"] is None)
    check(results["small"]["example"]["excluded"] is False)
    tiers = {tuple(row["id"]): row for row in results["plusscan0"]["rows"]}
    # The zero-height comparison used in study 093 has a different cut on M.
    records = [row for row in results["rankplusscan0"]["rows"] if row["independent"]]
    frozen = []
    controls = {}
    for k in pendulum_inputs.NAMES:
        h = results["mass" + k]
        w = h["window"]
        check(w["status"] == "minimum" and w["fast_axis"] == 0)
        check(w["scale"] == results["all" + k]["calibration"]["matched"]["scale"])
        check(Q(w["sin2_max"]) < Q("5.04e-24"))
        f = tuple(w["id"])
        check(any(row["id"] == list(f) for row in records))
        frozen.append(f)
        controls[k] = one(h, tiers[f])
    check(len(set(frozen)) == 5)
    check(set(frozen) == {tuple(v["id"]) for v in results["zero"]["rows"] if v["status"] == "open"})
    return {
        "classified": dict(count),
        "total": sum(count.values()),
        "floor": str(min(cases)),
        "sign_checks": loose,
        "calibrations": controls,
        "precision": ctx.dps,
        "quadratures": [68, 88],
    }
