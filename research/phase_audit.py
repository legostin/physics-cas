"""Independent interval checks at high precision using exact endpoint products."""

import json
from fractions import Fraction as Q

from mpmath import mp

from physics_cas.casimir_shells import check
from physics_cas.phase_cover import UNIT

from .drift_source import digest
from .phase_inputs import LABELS, OUT, WINDOWS
from .tone_source import HASH

ctx = mp.clone()
ctx.dps = 65


def value(q):
    return ctx.mpf(str(q))


def box_at(domain, path, pivot):
    # Reconstruct the actual rectangle without recursion or tree division.
    f, h = domain
    width = (h - f) * pivot
    n = m = 1
    i = j = 0
    for digit in path:
        if width * m > n:
            i = i * 2 + int(digit)
            n *= 2
        else:
            j = j * 2 + int(digit)
            m *= 2
    return f + (h - f) * i / n, f + (h - f) * (i + 1) / n, Q(j, m), Q(j + 1, m)


def line(row, code, t0, J, slopes, box, band, direction):
    """A tighter, high-precision upper bound on the signed oscillation.

    The four endpoint products bound every phase in the rectangle, even
    when time changes sign. Evaluate both endpoints and all interior peaks.
    """
    t, h, y = map(Q, row[:3])
    sign = row[3] * direction
    points = t - t0 - h, t - t0 + h
    f, w, p, q = box
    B = Q(band["amplitude"])
    d = sign * direction * y - max(sign * b * a for b in slopes for a in points) - J / 2
    if not code % 2:
        return sign, value(d - B), ctx.mpf(0)
    turns = [a * b for a in points for b in (f, w)]
    x = min(turns) + p
    z = max(turns) + q
    shift = Q(1 - sign, 4)
    tau = 2 * ctx.pi
    if ctx.ceil(value(x + shift)) <= ctx.floor(value(z + shift)):
        height = ctx.mpf(1)
    else:
        height = max(sign * ctx.cos(tau * value(a)) for a in (x, z))
    cost = value(band["drive"]) * value(max(map(abs, points))) / (tau * value(f))
    return sign, value(d - Q(band["error"])) - cost, height


def minimum(terms, B):
    # Minimize the maximum of one or two affine constraints at the ends
    # and the intersection, without choosing the sign of either slope.
    pts = [0, B]
    if len(terms) == 2:
        (d, c), (s, t) = terms
        if c != t:
            a = (d - s) / (c - t)
            if 0 < a < B:
                pts.append(a)
    return min(max(d - c * a for d, c in terms) for a in pts)


def check_band(test, spec):
    b = test["band"]
    direction = 1 if spec["direction"] == "lower" else -1
    slopes = [direction * Q(z) for z in spec["baseline"]]
    domain = tuple(1 / Q(t) for t in reversed(b["period"]))
    pivot = Q(spec["pivot"])
    t0, J = Q(b["origin"]), Q(spec["spread"])
    B = value(b["amplitude"])
    rows = spec["windows"]
    check(rows == WINDOWS and test["status"] == "excluded")
    cost = []
    used = set()
    tick = Q(0)
    count = 0
    last = 0
    for path, cuts in test["cells"]:
        check(set(path) <= {"0", "1"} and len(cuts) in (1, 2))
        # A prefix cover is a disjoint exact tiling in normalized address
        # space, independent of the chosen directions of the cuts.
        check(tick == Q(int("0" + path, 2), 2 ** len(path)))
        tick += Q(1, 2 ** len(path))
        last = max(last, len(path))
        rect = box_at(domain, path, pivot)
        terms = []
        for d, c, i, j in cuts:
            v = []
            for k, s in ((i, 1), (j, -1)):
                check(type(k) is int and 0 <= k < 2 * len(rows))
                used.add(LABELS[k // 2])
                r, l, u = line(rows[k // 2], k, t0, J, slopes, rect, b, direction)
                check(r == s)
                v.append((l, u))
            a = v[0][0] + v[1][0]
            w = v[0][1] + v[1][1]
            for x in (0, B):
                check(a - w * x + ctx.mpf("1e-54") >= (d - c * ctx.mpf(x)) / UNIT)
            terms.append((a, w))
        result = minimum(terms, B)
        check(result + ctx.mpf("1e-54") >= value(test["margin"]) > 0)
        cost.append(result)
        count += int(len(cuts) == 2)
    check(tick == 1)
    return {
        "boxes": len(cost),
        "pairs": count,
        "depth": last,
        "used": sorted(used),
        "compiled": test["margin"],
        "direct": ctx.nstr(min(cost), 12),
    }


def force(r):
    """Sample the actual sine and the translated optical response.

    This supplements the analytical bound. No time stepper or search
    results enter the test.
    """
    S = value(r["signal"])
    tau = 2 * ctx.pi
    count = 0
    for v in r["envelopes"]:
        b = v["band"]
        start, end = map(value, b["period"])
        for entry in v["entries"]:
            g = r["cases"][entry["index"]]
            e = value(g["energy"])
            m = g["frequency"]
            Dmin = value(g["global"]["q"])
            rest = sum(value(entry[k]) for k in ("casimir", "matter", "rest"))
            for edge in (0, 1):
                K = value(g["strength"][edge])
                a = value(g["original"][edge])
                l = (e / (S * K * a * Dmin)) ** ctx.mpf("0.25")
                h = value(g["cap"])
                for j in range(61):
                    lam = l * (h / l) ** (ctx.mpf(j) / 60)
                    P = lam * ctx.sqrt(S)
                    D = K * S * a * lam**4
                    u = e / D
                    w = m * ctx.sqrt(D) / P
                    beta = 1 - u / (8 * (1 - u / 10))
                    nu = w * ctx.sqrt(beta)
                    if not start <= tau / nu <= end:
                        continue
                    check(tau / nu <= value(g["global"]["period"][1]))
                    A = P * ctx.sqrt(e) / nu
                    check(A <= value(b["amplitude"]))
                    phi = ctx.acos(1 - u / 2)
                    for i in range(23):
                        x = phi * i / 22
                        check(P**2 * abs(ctx.sin(x / m) - x / m) <= value(b["error"]))
                        c = m * D * abs(beta * x - ctx.sin(x))
                        check(c + e / 2 + rest <= value(b["drive"]))
                        count += 1
    return count


def audit(results):
    raw = json.loads((OUT / "source.json").read_text())
    check(raw["sha256"] == HASH and raw["contrast_sha256"] == digest(WINDOWS))
    check(
        raw["conditions"] == 29
        and raw["windows"] == 25
        and raw["gate"] == 2
        and raw["records"] == 102
    )
    verified = {}
    for k in ("lower", "common", "upper", "tighter"):
        z = results[k]
        verified[k] = [check_band(t, z["input"]) for t in z["tests"]]
    return {
        "clock": raw,
        "digits": ctx.dps,
        "checks": verified,
        "sine_points": force(results["lower"]["reduction"]),
    }
