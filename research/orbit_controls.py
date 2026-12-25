"""Independent checks of the affine ranks, material witnesses and third-source threshold."""

from fractions import Fraction as Q
from itertools import combinations
from random import Random

import sympy as sp

from physics_cas import orbit

from .calibrate_inputs import PAPERS
from .coherence_inputs import CHANNELS, PDF
from .orbit_inputs import MAIN, inputs


def require(ok):
    if not ok:
        raise ArithmeticError("Проверка опыта 065 не прошла")


def dot(a, b):
    return sum((x * y for x, y in zip(a, b, strict=True)), Q(0))


def rows(spec):
    c = spec["coupled"]
    t = c["table"]
    h = c["modes"]["nuclear"]["effect"]
    data = t["observations"] | t["probes"]

    def row(x):
        return tuple(Q(x.get(k, "0")) for k in CHANNELS)

    probes = {
        k: (row(v["response"]) if "response" in v else tuple(-x for x in row(v["clock"])))
        + (Q(h.get(k, "0")),)
        for k, v in data.items()
    }
    charges = {k: row(v["charge"]) + (Q(v["effect"]["nuclear"]),) for k, v in c["sources"].items()}
    return probes, charges


def rank_test(r):
    """Central differences are exact here (individual degree at most two).
    Nonzero minors modulo a prime lower-bound rank over the rationals."""
    p = 1000003
    rng = Random(6501)
    a, b = rows(r["input"])
    table = r["input"]["coupled"]["table"]
    data = table["observations"] | table["probes"]

    def reduce(v):
        return v.numerator * pow(v.denominator, -1, p) % p

    a = {k: tuple(map(reduce, v)) for k, v in a.items()}
    b = {k: tuple(map(reduce, v)) for k, v in b.items()}
    pivots = {}

    def add(v):
        for i in sorted(pivots):
            if v[i]:
                v = [(x - v[i] * y) % p for x, y in zip(v, pivots[i], strict=True)]
        if any(v):
            i = next(j for j, w in enumerate(v) if w)
            factor = pow(v[i], -1, p)
            pivots[i] = [x * factor % p for x in v]

    result = {}
    for phase, key in (("observations", "initial"), ("probes", "with_probes")):
        for k in table[phase]:
            src = b[data[k]["source"]]

            def value(x, src=src, k=k):
                y = (*x[:4], x[0] * x[5])
                return (
                    (x[4] + sum(m * n for m, n in zip(src, y, strict=True)))
                    * sum(m * n for m, n in zip(a[k], y, strict=True))
                ) % p

            for _ in range(40):
                x = [rng.randrange(1, p) for _ in range(6)]
                row = []
                for i in range(6):
                    x[i] += 1
                    v = value(x)
                    x[i] -= 2
                    d = v - value(x)
                    x[i] += 1
                    row.extend(d * h % p for h in [*x, 1])
                add(row)
        require(len(pivots) + r["affine"][key]["dimension"] == 42)
        result[key] = len(pivots)
    return result


def twins(r):
    a, b = rows(r["input"])
    table = r["input"]["coupled"]["table"]
    values = []
    records = r["persistent"]["optical"]
    for model in records["models"]:
        t = Q(model["calibration"]["nuclear"])
        require(abs(t) <= 1)
        d = list(map(Q, model["axis"]))
        z = (*d, t * d[0])
        g = Q(model["universal"])
        den = Q(model["denominator"])
        require(den > 0)
        beta = {s: (g + dot(q, z)) / den for s, q in b.items()}
        require(beta == {"Sun": 1, "Earth": Q(1, 2)})
        y = {
            k: beta[v["source"]] * dot(a[k], z)
            for k, v in (table["observations"] | table["probes"]).items()
        }
        for k, v in table["observations"].items():
            lo, hi = map(Q, v["band"])
            require(lo <= y[k] <= hi)
        values.append((y, -d[1]))
    require(values[0][0] == values[1][0] and abs(values[1][1] - values[0][1]) == Q(records["gap"]))


def design(r):
    a, _ = rows(r["input"])
    t = r["input"]["coupled"]["table"]
    goal = sp.Matrix([0, -1, 0, 0, 0])
    for plan in r["plans"]:
        active = t["observations"] | {k: t["probes"][k] for k in plan["add"]}
        keys = [k for k, v in active.items() if v["source"] == "Sun"]
        mat = sp.Matrix([a[k] for k in keys]).T
        best = None
        for size in range(1, min(5, len(keys)) + 1):
            for indices in combinations(range(len(keys)), size):
                sub = mat[:, list(indices)]
                if sub.rank() != size or sub.row_join(goal).rank() != size:
                    continue
                w = sub.gauss_jordan_solve(goal)[0]

                def err(v):
                    if "band" in v:
                        lo, hi = map(Q, v["band"])
                        return (hi - lo) / 2
                    return Q(v["error"])

                radius = sum(
                    abs(Q(x)) * err(active[keys[i]]) for i, x in zip(indices, w, strict=True)
                )
                best = radius if best is None else min(best, radius)
        require(plan["worst"] == (str(best) if best is not None else None))


def limits(r):
    """Four solar material contrasts determine the effective channels by inversion.
    Keep the one free product and solve the source contrast separately."""
    a, b = rows(r["input"])
    y = {k: Q(v) for k, v in r["input"]["exact"].items()}
    names = ["be_al", "sunTi", "Al_PtRh", "Ti_TA6V"]
    mat = sp.Matrix([a[k][:4] for k in names])
    v = mat.inv() * sp.Matrix([y[k] for k in names])
    h = -(mat.inv() * sp.Matrix([a[k][4] for k in names]))
    require(list(map(Q, h)) == [0, Q(1, 55), -Q(54, 3025), Q(7, 4675)])
    ratio = y["be_ti"] / y["sunTi"]
    ends = []
    for z in (-abs(v[0]), abs(v[0])):
        x = tuple(map(Q, v + h * z)) + (Q(z),)
        gain = {s: dot(w, x) for s, w in b.items()}
        square = (gain["Sun"] - gain["Earth"]) / (1 - ratio)
        require(square > 0)
        response = y["sunTi"] * (1 - (gain["Sun"] - gain["Lab"]) / square)
        ends.append((-x[1], response))
    (lo, u), (hi, w) = sorted(ends)
    threshold = abs(u - w) / 2
    require(
        r["inverse"]["ranges"]["optical"] == [{"ends": [str(lo), str(hi)], "closed": [True, True]}]
    )
    probe = r["inverse"]["resolution"]["optical"]["probes"]["labTi"]
    require(Q(probe["threshold"]) == threshold)
    return {"clock": [str(lo), str(hi)], "lab": [str(u), str(w)], "threshold": str(threshold)}


def controls(results):
    cfg = inputs()
    r = results["materials"]
    require(len(r["plans"]) == 46 and not any(p["finite"] for p in r["plans"]))
    for k in ("materials", "linked", "altered"):
        twins(results[k])
    design(results["choices"])
    for w in r["actions"]["alternatives"]:
        another = orbit.study(r["input"] | {"seed": w["first_order"] | {"steps": ["0"]}})
        require(another["actions"]["base"]["values"] == w["values"] and not w["outside_bands"])
    require(results["normal"]["inverse"]["ranges"] == results["control"]["inverse"]["ranges"])
    y = cfg["reveal"]["tested"]["optical"]
    require(
        results["after"]["inverse"]["ranges"]["optical"] == [{"ends": y, "closed": [True, True]}]
    )
    require(results["after"]["inverse"]["ranges"] == results["rejected"]["inverse"]["ranges"])
    normal = limits(results["normal"])
    altered = limits(results["before"])
    require(limits(results["precise"]) == altered)
    require(Q(normal["threshold"]) == 0 < Q(altered["threshold"]))
    return {
        "rank_checks": {
            k: rank_test(results[k]) for k in ["materials", "altered", "choices", "third"]
        },
        "normal": normal,
        "altered": altered,
        "source_isotopes": {k: list(v) for k, v in MAIN.items()},
        "papers": PAPERS | {"2301.01186v1": PDF["2301.01186v1"]},
    }
