"""Checks for paired geometry. Walk assignments, substitute witnesses and extend the search."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product

from physics_cas.mirror_design import plan, tune
from physics_cas.mirror_lean import universal
from physics_cas.mirror_models import check, generate

from .mirror_inputs import two_sources


def independent(sizes):
    # Grow the number of pairs by one, retaining the two first derivatives
    # of the logarithmic wrapping volumes of each individual copy.
    sectors = ((0, 0), (1, 1), (-1, 1), (0, 2))
    options = Counter()
    for r in (-1, 0, 1):
        for c in product(sectors, repeat=3):
            options[(-2 * r, *(p for p, _ in c), *(-r * i for _, i in c))] += 1
    counts = Counter({(0,) * 7: 1})
    final = Counter()
    for n in range(1, max(sizes) + 1):
        next_counts = Counter()
        for (v, a, b, c, x, y, z), weight in counts.items():
            for (V, A, B, C, X, Y, Z), mult in options.items():
                next_counts[(v + V, a + A, b + B, c + C, x + X, y + Y, z + Z)] += weight * mult
        counts = next_counts
        if n in sizes:
            for (v, a, b, c, x, y, z), weight in counts.items():
                final[(n, v, a * a + x, b * b + y, c * c + z)] += weight
    return final


def charges():
    p = two_sources()
    coeff = p["parameters"]["nuclear"]["bodies"]
    return {
        k: (
            Q(v["qcd"]) - Q(coeff[k]["qcd"]) / 10,
            Q(v["qcd"]) + Q(coeff[k]["qcd"]) / 10,
            Q(v["alpha"]),
        )
        for k, v in p["bodies"].items()
    }


def table():
    c = charges()
    s, S, A = c["Earth"]
    b, r = c["Be"], c["Rh"]
    return s, S, A, b[0] - r[0], b[1] - r[1], r[2] - b[2]


def sharp(result):
    check(result["best"] == "Be_Rh")
    return universal(Q(result["pairs"]["Be_Rh"]["lower"]), *table())


def find_failures():
    p = two_sources()
    b = p["bodies"]

    def xy(i):
        return Q(b[i]["qcd"]), Q(b[i]["alpha"])

    weights = {
        key: (xy(i)[0] - xy(j)[0], xy(i)[1] - xy(j)[1], Q(0)) for key, (i, j) in p["pairs"].items()
    }
    weights.update({s: (*xy(s), Q(1)) for s in p["source"]})
    examples = tune(weights, 6)
    check(weights.keys() - examples.keys() == {"V_Ti"})
    for key, row in examples.items():
        v, powers = raw_axis(row["tracks"], row["wrapping"])
        y, l, c = powers
        u = Q(77 * y + 23 * l, 100)
        d = Q(row["K"]) * c
        x, a, g = weights[key]
        check(all((v, y, l, c, u)) and d * x + u * a + v * g / 2 == 0)
    return examples


def raw_axis(tracks, wrapping):
    # Compute Z''(0) from the second-order product rule for the individual
    # radius factors, rather than from the squared sum used in the search.
    powers = []
    for choice in wrapping:
        first = 0
        second = 0
        for r, j in zip(tracks, choice, strict=True):
            for sigma in (-1, 1):
                if j in (sigma, 2):
                    second += 1 - r + 2 * first * sigma
                    first += sigma
        powers.append(second)
    return -2 * sum(tracks), powers


def substitute(result):
    b = result["input"]["bodies"]
    coeff = result["input"]["parameters"]["nuclear"]["bodies"]
    for key, report in result["pairs"].items():
        check(report["attained"])
        w = report["witness"]
        prof = w["profile"]
        v, (y, l, c) = raw_axis(
            prof["tracks"], [prof["wrapping"][k] for k in ("hyper", "weak", "color")]
        )
        par = w["parameters"]
        k = 6 + Q(par["strong"])
        mix = Q("0.23") + Q(par["angle"])
        f = Q(par["nuclear"])
        check(5 <= k <= 7 and Q(".22") <= mix <= Q(".24") and abs(f) <= Q(".1"))
        e = -(1 - mix) * y - mix * l

        i, j = result["input"]["pairs"][key]
        values = {}
        for body in ("Earth", i, j):
            q = Q(b[body]["qcd"]) + Q(coeff[body]["qcd"]) * f
            values[body] = (-k * c * q + Q(b[body]["alpha"]) * e - Q(v, 2)) / len(prof["tracks"])
        x = e / len(prof["tracks"])
        check(x and Q(w["variation"]) == x)
        check(2 * values["Earth"] * (values[i] - values[j]) == x * Q(w["signed_ratio"]))
        check(abs(Q(w["signed_ratio"])) == Q(report["lower"]))


def design():
    p = two_sources()
    menus = {k: {name: (i, j, Q(1)) for name, (i, j) in p["pairs"].items()} for k in p["source"]}
    existing = {
        "Earth": {"Be_Ti": ("Be", "Ti", Q(390)), "TA6V_PtRh": ("TA6V", "PtRh", Q("9.1"))},
        "Sun": {"Be_Ti": ("Be", "Ti", Q(1250)), "Be_Al": ("Be", "Al", Q(210))},
    }
    return {
        name: plan(charges(), p["source"], menu, Q(5, 6), Q(7))
        for name, menu in (("equal", menus), ("existing", existing))
    }


def controls(results):
    spectrum = independent([1, 2, 3, 4])
    check(spectrum == generate([1, 2, 3, 4], [-1, 0, 1], ["hyper", "weak", "color"])[0])
    for key in ("survey", "four"):
        case = results[key]
        subset = {row: v for row, v in spectrum.items() if row[0] in case["input"]["sizes"]}
        check(len(subset) == case["profiles"])
        check(sum(subset.values()) == case["configurations"])
        check(sum(v for row, v in subset.items() if all(row)) == case["multiplicity"])
        substitute(case)
    return {
        "first_at_fixed_matching": find_failures(),
        "design": design(),
        "table": list(map(str, table())),
        "by_size": {str(n): sum(k[0] == n and all(k) for k in spectrum) for n in range(1, 5)},
    }
