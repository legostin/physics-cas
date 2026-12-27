"""Independent checks. Reconstruct determinants from a tensor grid of physical charges."""

from fractions import Fraction as Q
from itertools import product
from math import comb, lcm

import sympy as sp

from physics_cas.anchor_geometry import check
from physics_cas.tone_data import PI

from .anchor_inputs import DECADE, MODELS, PI_UP, RESPONSE, TRIAL, UNIT, UNIT_DOWN, day
from .calibrate_inputs import materials
from .orbit_inputs import sources
from .tone_inputs import PLANCK_EV_S


def coefficients():
    """Use isotope charges directly. No use of solver vertices or determinant convolution."""
    earth = sources()["Earth"]
    bodies = materials()

    def mass(row):
        return 1 - sum(Q(row[k]) for k in ("q", "electron", "delta"))

    a, b = bodies["TA6V"], bodies["PtRh"]
    for j in range(5):
        t = Q(j - 2, 2)
        yield (
            mass(earth["charge"]) - t * Q(earth["effect"]["nuclear"]),
            Q(earth["charge"]["alpha"]),
            mass(a) - mass(b) - t * (a["term"] - b["term"]) / 10,
            a["alpha"] - b["alpha"],
        )


def inverse():
    # Clear positive common denominators. Only signs matter.
    table = sp.Matrix(
        [[comb(4, i) * x**i * (4 - x) ** (4 - i) for i in range(5)] for x in range(5)]
    ).inv()
    den = lcm(*(int(z.q) for z in table))
    return [[int(table[i, j] * den) for j in range(5)] for i in range(5)]


def all_positive(grid, inv):
    # Transform one axis in each pass. The samples are exact integers.
    for stride in (1, 5, 25):
        tmp = [0] * 125
        for i in range(125):
            j = (i // stride) % 5
            start = i - j * stride
            row = inv[j]
            tmp[i] = (
                grid[start] * row[0]
                + grid[start + stride] * row[1]
                + grid[start + 2 * stride] * row[2]
                + grid[start + 3 * stride] * row[3]
                + grid[start + 4 * stride] * row[4]
            )
        grid = tmp
    return min(grid) >= 0


def check_box(profile, signs, n, grid, scale, inv):
    denom = scale**2
    low, high = Q(profile["lower"]), Q(profile["upper"])
    lower, upper = int(low * denom), int(high * denom)
    check(lower == low * denom and upper == high * denom)
    _, l, c = signs
    table = []
    for a, b, e, h in grid:
        for w in range(44, 49):
            for k in range(1000, 1401, 100):
                s1, s2, s3 = b * (w - 200), -w * b, -k * a
                d1, d2, d3 = h * (w - 200), -w * h, -k * e
                s = s1 + l * s2 + c * s3
                d = d1 + l * d2 + c * d3
                table.append((s * d, d, s1, s2, s3, d1, d2, d3))
    checked = 0
    for x, y, z in product(range(-1, 2), repeat=3):
        if (x, y, z) > (0, 0, 0) or (not n and (x or y or z)):
            continue
        tr, det, rev = [], [], []
        for m, delta, s1, s2, s3, d1, d2, d3 in table:
            u = s1 * x + s2 * y + s3 * z
            v = s1 * x + l * s2 * y + c * s3 * z
            p = d1 * x + d2 * y + d3 * z
            q = d1 * x + l * d2 * y + c * d3 * z
            a = m + n * u * p
            d = m + n * v * q
            off = 2 * delta * scale + n * (u * q + v * p)
            tr.append(a + d)
            det.append(4 * (a - lower) * (d - lower) - off**2)
            rev.append(4 * (upper - a) * (upper - d) - off**2)
        check(all_positive(det, inv) and all_positive(rev, inv))
        check(all_positive([t - 2 * lower for t in tr], inv))
        check(all_positive([2 * upper - t for t in tr], inv))
        checked += 1
    check(checked == profile["types"])
    return checked


def independent(results):
    rows = list(coefficients())
    unit = lcm(10**6, *(x.denominator for r in rows for x in r))

    grid = [tuple(int(x * unit) for x in r) for r in rows]
    inv = inverse()
    total = 0
    for name in MODELS:
        g = results[name]["generator"]
        check(g["sectors"] == ["hyper", "weak", "color"] and len(g["profiles"]) == 4)
        for key, row in g["profiles"].items():
            s = [1 if c == "P" else -1 for c in key[3:]]
            total += check_box(row, s, g["dormant"], grid, unit * 200, inv)
            check(0 <= Q(row["sample"]["ratio"]) - Q(row["lower"]) <= Q(1, 10**12))
    return {"matrices": total, "grid_points": total * 125, "signs": total * 125 * 4}


def failure():
    source, a, contrast, p = list(coefficients())[-1]
    # Family (+,+,-) with a repeated dormant wrap (+,+,+).
    k = 5
    u = source * k - a
    v = contrast * k - p

    def actual(n, x, y):
        col = -k * (x - y)
        em = -(x + y)
        active = (x + u * y) * (v * y) + (y + u * x) * (v * x)
        return (active + n * (source * col + a * em) * (contrast * col + p * em)) / (x * x + y * y)

    low = actual(141, 23, 20)
    high = actual(141, 1, 1)
    check(low < 0 < high and actual(140, 23, 20) > 0)
    return {
        "wrap": [1, 1, 1],
        "signs": [1, 1, -1],
        "K": 5,
        "nuclear": "1/10",
        "directions": {"23_20": str(low), "1_1": str(high)},
    }


def trial(inputs, source, key="trial"):
    # Populate only two axes. K=5, mixPPP, upper nuclear endpoint.
    # An unpopulated axis can have zero wraps, so this is in the larger library.
    p = TRIAL if key == "trial" else DECADE
    check(source[key]["model"] == p and source[key]["passed"] == 94)
    check(Q(source[key]["maximum"]) < 2)
    c, b, u, v = map(Q, (p["period"], p["background"], p["cos"], p["sin"]))
    slow = Q(p["slow"])
    amp2 = (u * u + v * v) / (RESPONSE * b) ** 2
    max_fast = Q("8.11") / (RESPONSE * b)
    check(amp2 <= max_fast**2)
    fraction = (2 * PI_UP) ** 2 * (amp2 / c**2 + (b / slow) ** 2) / UNIT_DOWN
    q, a, d, h = list(coefficients())[-1]
    beta, delta = 5 * q + a, 5 * d + h
    midpoint = beta * delta * b**2
    check(beta > 0 and delta > 0)
    t0 = p["reference"] + p["slow_center"]
    span = max(abs(t0 - day(t)) for t in ("2016-04-25", "2018-10-19"))
    # cos² - 1 = -sin² and |sin x| <= |x|. Cover the full mission.
    error = beta * delta * (amp2 + (b * 2 * PI_UP * span / slow) ** 2) + 2 * delta * max_fast * b
    low = min(Q("0.98") * (midpoint - 10 * error), Q("1.02") * (midpoint - 10 * error))
    high = Q("1.02") * (midpoint + 10 * error)
    limits = {}
    for method in ("adam", "mecm"):
        records = inputs[method]["segments"]
        limit = min(Q(val[2]) * Q("0.98") for val in records.values())
        check(source["mission"]["lower_at_most"] < low < high < limit)
        limits[method] = str(limit)
    return {
        "fraction_upper": str(fraction),
        "scaled_fast_squared": str(amp2),
        "mass_ev": [str(PLANCK_EV_S / (86400 * t)) for t in (c, slow)],
        "satellite": {
            "bounds": [str(low), str(high)],
            "limits": limits,
            "sessions": 18,
            "segments": 19,
            "variation": 10,
        },
    }


def periods(results):
    s = Q(results["standard"]["clock"]["levels"][0]["slope"])
    t = 4 * PI * s / UNIT
    return {
        "minimum_period_times_fraction": str(t),
        "mass_max_per_fraction": str(PLANCK_EV_S / (86400 * t)),
        "periods_at_fraction": {str(f): str(t / f) for f in (1, Q(1, 100), Q(15, 10**7))},
    }


def controls(inputs, results, source):
    return {
        "period": periods(results),
        "independent": independent(results),
        "change": failure(),
        "witness": trial(inputs, source),
        "decade": trial(inputs, source, "decade"),
    }
