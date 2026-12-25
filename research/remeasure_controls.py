"""Independent four-contrast elimination, finite differences and physical witnesses."""

from fractions import Fraction as Q
from itertools import product

import sympy as sp

from .orbit_controls import dot, rows
from .orbit_inputs import inputs as original

SOLAR = ("be_al", "sunTi", "Al_PtRh", "Ti_TA6V")


def require(x):
    if not x:
        raise ArithmeticError("Не прошла независимая проверка 066")


def chart(report):
    a, q = rows(report["input"])
    m = sp.Matrix([a[k][:4] for k in SOLAR])
    inv = m.inv()
    delta = Q(1, 10**6)
    earth, lab = q["Earth"], q["Lab"]
    sun = list(q["Sun"])
    sun[1] -= delta

    def express(row):
        coeff = tuple(map(Q, sp.Matrix([row[:4]]) * inv))
        require(sum(c * a[k][4] for c, k in zip(coeff, SOLAR, strict=True)) == row[4])
        return dict(zip(SOLAR, coeff, strict=True))

    h = express([x - y for x, y in zip(sun, earth, strict=True)])
    j = express([x - y for x, y in zip(earth, lab, strict=True)])
    return h, j, delta


def value(weights, y):
    return sum(x * y[k] for k, x in weights.items())


def direct(law, y):
    h, j, delta = law
    z = y["sunTi"] - y["be_ti"]
    w = y["be_ti"] - y["labTi"]
    return (value(h, y) - z * value(j, y) / w) / delta


def sensitivity(law, bands):
    # For any two data vectors, the finite-difference coefficients
    # involve only two ratios. Bound each linear fraction by its corner
    # extrema, then use the four combinations for different vectors.
    h, j, delta = law
    ratios = []
    for corner in product(*bands.values()):
        y = dict(zip(bands, corner, strict=True))
        w = y["be_ti"] - y["labTi"]
        require(w < 0)
        ratios.append(((y["sunTi"] - y["be_ti"]) / w, value(j, y) / w))
    box = [(min(a), max(a)) for a in zip(*ratios, strict=True)]
    factors = {k: Q(0) for k in bands}
    for s, t in product(*box):
        for k in bands:
            c = h.get(k, 0) - s * j.get(k, 0)
            c -= t * ((k == "sunTi") - (k == "be_ti") - s * ((k == "be_ti") - (k == "labTi")))
            factors[k] = max(factors[k], abs(c / delta))
    return factors


def nonnegative(f):
    # Check endpoints and, when applicable, the interior stationary point.
    u, v = f(0), f(1)
    require(min(u, v) >= 0)
    a = 2 * (u + v - 2 * f(Q(1, 2)))
    b = v - u - a
    if a > 0 and -2 * a < b < 0:
        require(f(-b / (2 * a)) >= 0)


def inspect(report, result, bands, law):
    a, q = rows(report["input"])
    t = report["input"]["coupled"]["table"]
    obs = t["observations"] | t["probes"]
    points = []
    links = 0
    for part in result["branches"]:
        if "models" not in part:
            continue
        require(part["reference"] == "Sun" and part["zero"] is None)
        models = []
        for w in part["models"]:
            x = tuple(map(Q, w["axis"]))
            u = Q(w["calibration"]["nuclear"])
            require(abs(u) <= 1)
            x = x + (u * x[0],)
            g, d = Q(w["universal"]), Q(w["denominator"])
            require(d > 0 and g + dot(q["Sun"], x) == d)
            y = {k: (g + dot(q[obs[k]["source"]], x)) * dot(a[k], x) / d for k in bands}
            require(all(lo <= y[k] <= hi for k, (lo, hi) in bands.items()))
            if law:
                require(direct(law, y) == -x[1])
            points.append(-x[1])
            models.append((x, g, d))
        for i, j in part["segments"]:
            links += 1
            x, g, d = models[i]
            u, h, f = models[j]
            require(x[0] * u[0] >= 0)
            for k, (lo, hi) in bands.items():
                s = obs[k]["source"]
                l0, l1 = dot(x, a[k]), dot(u, a[k])
                z0, z1 = g + dot(x, q[s]), h + dot(u, q[s])
                for sign, b in ((1, lo), (-1, hi)):

                    def test(t, sgn=sign, b=b, l0=l0, l1=l1, z0=z0, z1=z1, d=d, f=f):
                        return sgn * (
                            ((1 - t) * l0 + t * l1) * ((1 - t) * z0 + t * z1)
                            - b * ((1 - t) * d + t * f)
                        )

                    nonnegative(test)
    expected = result["inner"]["optical"]
    require(
        points
        and min(points) == Q(expected[0]["ends"][0])
        and max(points) == Q(expected[-1]["ends"][1])
    )
    return (max(points) - min(points)) / 2, len(points), links


def controls(results):
    plan = results["plan"]
    law = chart(plan)
    data = plan["input"]
    bands = {k: tuple(map(Q, v)) for k, v in data["bands"].items()}
    truth = original()
    y = {k: Q(v) for k, v in truth["exact3"]["exact"].items()}
    target = Q(truth["reveal"]["tested"]["optical"][0])
    require(direct(law, y) == target)
    require(all(lo <= y[k] <= hi for k, (lo, hi) in bands.items()))
    factors = sensitivity(law, bands)
    r = plan["intervals"]["repeat"]
    best = r["best"]
    trials = {}
    for k, v in r["candidates"].items():
        e = Q(data["repeat"]["errors"][k])
        center = sum(bands[k]) / 2
        trial = bands | {k: (center - e, center + e)}
        lower, n, links = inspect(plan, v["trial"], trial, law)
        upper = sum(factors[j] * (hi - lo) / 2 for j, (lo, hi) in trial.items())
        require(lower == Q(v["lower"]) and lower <= upper)
        trials[k] = {"lower": str(lower), "upper": str(upper), "models": n, "segments": links}
    require(
        best == "Ti_TA6V"
        and Q(trials[best]["upper"]) < min(Q(v["lower"]) for k, v in trials.items() if k != best)
    )
    records = {}
    for k in ("survey", "chosen", "lab", "normal", "all", "six", "coarse"):
        r = results[k]
        intervals = {name: tuple(map(Q, v)) for name, v in r["input"]["bands"].items()}
        base = r["intervals"]["sources"]["Sun"]
        rad, n, links = inspect(r, base, intervals, law if k not in ("normal", "six") else None)
        endpoints = base["outer"]["optical"]
        require(len(endpoints) == 1)
        a, b = map(Q, endpoints[0]["ends"])
        expected = (
            target
            if k != "normal"
            else -3
            * (Q(rows(r["input"])[1]["Sun"][0]) * 11 + Q(rows(r["input"])[1]["Sun"][1]) * 3 - 1)
        )
        require(a <= expected <= b and 0 <= b - a - 2 * rad < Q(1, 10**7))
        records[k] = {
            "width": str(b - a),
            "gap": str(b - a - 2 * rad),
            "models": n,
            "segments": links,
        }
    require(
        all(
            results[k]["intervals"]["outer"] == results["chosen"]["intervals"]["outer"]
            for k in ("retained", "rejected")
        )
    )
    require(
        results["published"]["intervals"]["inner"]["optical"]
        == [{"ends": [None, None], "closed": [False, False]}]
    )
    return {
        "weights": [{k: str(v) for k, v in row.items()} for row in law[:2]],
        "factors": {k: str(v) for k, v in factors.items()},
        "repeats": trials,
        "checks": records,
    }
