"""Independent count, endpoint substitution, and robustness controls for study 069."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product

from .calibrate_inputs import materials
from .orbit_inputs import sources
from .origin_inputs import geometric


def require(ok):
    if not ok:
        raise ArithmeticError("Независимая проверка 069 не прошла")


def profiles():
    # Add one dimension at a time, accounting for both orientations and
    # all eight possible memberships. No binomial-power formula.
    tally = Counter({(0, 0, 0, 0): 1})
    for n in range(1, 7):
        new = Counter()
        for v, c in tally.items():
            for s in (-1, 1):
                for mask in product((0, 1), repeat=3):
                    new[tuple(x + s * y for x, y in zip(v, (1, *mask), strict=True))] += c
        tally = new
        require(sum(tally.values()) == 16**n)
        for v, c in tally.items():
            if v >= tuple(-x for x in v):
                yield (n, *v), c if not any(v) else 2 * c


def name(profile):
    n, j, *powers = profile
    return f"d{n}m{(n - j) // 2}_" + "_".join(str(x).replace("-", "n") for x in powers)


def coefficients():
    bodies = materials()
    earth = sources()["Earth"]
    earth = {k: Q(v) for k, v in earth["charge"].items()} | {
        "term": Q(earth["effect"]["nuclear"]) * 10
    }

    def v(r):
        return [sum(r[k] for k in ("q", "delta", "electron")), r["alpha"], r["term"]]

    a, b = (v(bodies[k]) for k in ("TA6V", "PtRh"))
    diff = [x - y for x, y in zip(a, b, strict=True)]
    mean = [(x + y) / 2 for x, y in zip(a, b, strict=True)]
    return {"earth": v(earth), "diff": diff, "mean": mean}


def envelope():
    data = coefficients()
    for t in (-Q("0.1"), Q("0.1")):
        (E, a), (D, b), (M, c) = ((q + t * x, y) for q, y, x in data.values())
        require(1 - E >= Q("0.91") and abs(a) <= Q("0.002"))
        require(-D >= Q("0.0027") and abs(b) <= Q("0.002"))
        require(abs(1 - M) <= 1 and abs(c) <= Q("0.004"))
    return {k: list(map(str, row)) for k, row in data.items()}


def sensitivity(profiles, band, strong=6, weak=23, nuclear=Q(0)):
    """Directly invert MICROSCOPE, then check which other bands can bind first."""
    g = geometric()
    nuclei = materials()
    solar = sources()
    table = {}
    for k, b in g["bodies"].items():
        t = Q(solar[k]["effect"]["nuclear"]) * 10 if k in solar else nuclei[k]["term"]
        table[k] = Q(b["qcd"]) - nuclear * t, Q(b["alpha"])
    records = {}
    for prof in profiles:
        n, s, j, l, k = prof
        alpha = Q(-j * (100 - weak) - l * weak, 100)
        if not alpha and not k:
            continue
        h = Q(4, 2 * n + s * s)
        c = {key: -strong * k * q + alpha * a - Q(s, 2) for key, (q, a) in table.items()}
        a, b = c["TA6V"], c["PtRh"]
        f = h * c["Earth"]
        # In this grid c_E and the contrast are nonzero in active sectors.
        y = Q(61 if f * (a - b) > 0 else -91, 10**16)
        z = y / (f * (a - b - y * (a + b) / 2))
        require(0 < z < 1)
        for row in g["observations"].values():
            x1, x2 = [1 + h * z * c[row["source"]] * c[key] for key in row["pair"]]
            value = 2 * (x1 - x2) / (x1 + x2)
            lo, hi = (Q(v) / 10**15 for v in row["band"])
            require(x1 > 0 and x2 > 0 and lo <= value <= hi)
            if row["pair"] == ["TA6V", "PtRh"]:
                require(value == y)
        xref = 1 + h * z * c["Sun"] * c["Earth"]
        require(xref > 0)
        clock = -(10**12) * z * h * c["Sun"] * alpha / xref
        records[prof] = (z, clock)
    require(len(records) == 2324)
    order = sorted(records, key=lambda p: records[p][1])
    fits = [name(p) for p in order if records[p][1] <= band[1]]
    linked = {p: val[0] for p, val in records.items() if all(p[1:])}
    best = max(linked, key=linked.get)
    return {
        "K": strong,
        "weak": weak,
        "nuclear": str(nuclear),
        "compatible": fits,
        "max_z": str(linked[best]),
        "best": name(best),
        "clock": [
            {"model": name(p), "end": str(records[p][1])}
            for p in (order[0], order[1], order[-2], order[-1])
        ],
    }


def cross_check(results):
    # Evaluate the exact state ratios as in 068 from a common unscaled
    # acceleration, before conversion to the two hyperfine responses.
    s = results["recover"]
    k = s["simulation"]["model"]
    sample = s["after"]["examples"][k]
    w = sample["witness"]
    z = Q(w["z"])
    c = {key: Q(val) for key, val in sample["masses"].items()}
    observed = results["combined"]["input"]
    m = {key: Q(val) for key, val in observed["states"].items()}
    x = {
        k: 1 + z * c["Earth"] * c[body] / 12
        for k, body in {"a": "Rb85", "b": "rb_b", "c": "Rb87", "d": "rb_d"}.items()
    }
    require(all(v > 0 for v in x.values()))
    for key, row in (observed["observations"] | observed["targets"]).items():
        if "eta" in row:
            a, b = row["eta"]
            y = 2 * 10**10 * (x[a] - x[b]) / (x[a] + x[b])
        else:
            f = [(m[b] * x[b] - m[a] * x[a]) / (m[b] - m[a]) for a, b in (("a", "b"), ("c", "d"))]
            y = (f[0] - f[1]) / x["c"]
        require(y == Q(w["signals"]["rb_" + key]))
    return {"z": str(z), "accelerations": {k: str(v) for k, v in x.items()}}


def controls(results):
    tally = dict(profiles())
    ids = {name(k) for k in tally}
    unit = results["unit"]
    require(len(ids) == unit["count"] and sum(tally.values()) == unit["labelled"])
    require(sum(v for k, v in tally.items() if all(k[1:])) == results["linked"]["labelled"])
    require(ids == {s for row in unit["initial"]["classes"].values() for s in row})
    band = tuple(map(Q, results["recover"]["simulation"]["synthetic"]))
    require(band[0] < band[1] < 0)
    tests = [
        sensitivity(tally, band, K, f, t)
        for K, f, t in [
            (6, 23, 0),
            (5, 23, 0),
            (7, 23, 0),
            (6, 22, 0),
            (6, 24, 0),
            (6, 23, Q("-0.1")),
            (6, 23, Q("0.1")),
        ]
    ]
    r = results["mixed"]["initial"]
    require(tests[0]["max_z"] == r["linked"]["max"]["z"])
    require(tests[0]["compatible"] == [results["recover"]["simulation"]["model"]])
    zone = r["all"]["targets"]["clock"]["design"]["widest_finite"]
    require([a["end"] for a in tests[0]["clock"][:2]] == zone["interval"]["ends"])
    return {
        "count": len(tally),
        "assignments": sum(tally.values()),
        "envelope": envelope(),
        "states": cross_check(results),
        "sensitivity": tests,
    }
