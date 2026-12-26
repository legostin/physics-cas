"""Direct four-row inversion and evaluation in untransformed physical parameters."""

from fractions import Fraction as Q

import sympy as sp

from .orbit_controls import dot, rows
from .remeasure_controls import SOLAR, nonnegative


def require(ok):
    if not ok:
        raise ArithmeticError("Независимая проверка 067 не прошла")


def extent(parts):
    require(len(parts) == 1 and all(parts[0]["closed"]))
    return tuple(map(Q, parts[0]["ends"]))


def direct(results):
    ideal = results["ideal"]
    a, q = rows(ideal["input"])
    y = {k: Q(v) for k, v in ideal["input"]["exact"].items()}
    change = (Q(0), Q(1, 55), -Q(54, 3025), Q(7, 4675), Q(1))
    require(all(dot(r, change) == 0 for r in [*a.values(), *q.values()]))
    b = sp.Matrix([a[k][:4] for k in SOLAR])
    x = tuple(map(Q, b.inv() * sp.Matrix([y[k] for k in SOLAR]))) + (Q(0),)
    earth, lab = (y[key] / y["sunTi"] for key in ("be_ti", "labTi"))
    require(y["ti_pt"] == earth * dot(a["ti_pt"], x))
    d = (dot(q["Earth"], x) - dot(q["Lab"], x)) / (earth - lab)
    require(d > 0)
    r = (1 - earth) * d - dot(q["Sun"], x) + dot(q["Earth"], x)
    require(r == x[1] / 10**6)
    ends = sorted(-x[1] - t * x[0] / 55 for t in (-1, 1))
    delta = sorted(-r / e for e in ends)
    report = ideal["inverse"]
    require(extent(report["ranges"]["optical"]) == tuple(ends))
    require(extent(report["ranges"]["optical@solar"]) == (-r, -r))
    require(extent(report["parameters"]["outer"]["solar"]) == tuple(delta))
    target = Q(results["revealed"]["input"]["tested"]["optical"][0])
    require(target == -x[1])
    mixed = results["anchored"]["inverse"]["conditional"]["inner"]
    require(extent(mixed["solar"]) == (-Q(1, 10000), Q(1, 10000)))
    require(
        extent(mixed["matter"])
        == tuple(sorted((r + target * u) / x[0] for u in extent(mixed["solar"])))
    )
    # Reconstruct four different explanations of the same seven readings.
    checks = []
    for t, extra in [(-1, Q(0)), (1, Q(0)), (0, Q(0)), (0, r / x[0])]:
        w = tuple(v + t * x[0] * u for v, u in zip(x, change, strict=True))
        shift = (r - extra * w[0]) / w[1]
        g = earth * d - dot(q["Earth"], w)
        gains = {s: (g + dot(h, w)) / d for s, h in q.items()}
        gains["Sun"] += (shift * w[1] + extra * w[0]) / d
        require(gains["Sun"] == 1)
        table = ideal["input"]["coupled"]["table"]
        channels = table["observations"] | table["probes"]
        require(all(dot(a[k], w) * gains[channels[k]["source"]] == v for k, v in y.items()))
        cross = y["labTi"] + (shift * w[1] + 2 * extra * w[0]) * y["sunTi"] / d
        clone = y["labTi"] + (shift * w[1] + extra * w[0]) * y["sunTi"] / d
        checks.append(
            {
                "nuclear": t,
                "solar": str(shift),
                "matter": str(extra),
                "optical": str(-w[1]),
                "auxTi": str(cross),
                "cloneTi": str(clone),
            }
        )
    require(len({row["cloneTi"] for row in checks}) == 1)
    require(checks[-1]["cloneTi"] == results["copy"]["input"]["exact"]["cloneTi"])
    require(checks[-1]["auxTi"] == results["separate"]["input"]["exact"]["auxTi"])
    require(checks[-2]["auxTi"] != checks[-1]["auxTi"])
    require(results["plan"]["release"]["design"]["optimal"] == [["auxTi"]])
    inferred = results["separate"]["inverse"]["parameters"]["outer"]
    require(extent(inferred["solar"]) == (0, 0))
    require(extent(inferred["matter"]) == (r / x[0], r / x[0]))
    return {
        "D": str(d),
        "R": str(r),
        "X": list(map(str, x)),
        "examples": checks,
        "gap": str(abs(Q(checks[-1]["auxTi"]) - Q(checks[-2]["auxTi"]))),
    }


def paths(result, *, joint=False):
    inp = result["input"]
    a, q = rows(inp)
    table = inp["coupled"]["table"]
    readings = table["observations"] | table["probes"]
    src = {k: v["source"] for k, v in readings.items()}
    bands = {k: tuple(map(Q, pair)) for k, pair in inp["bands"].items()}
    fit = result["intervals"]
    if joint:
        bands["optical"] = tuple(map(Q, inp["tested"]["optical"]))
        src["optical"] = "Sun"
        a["optical"] = (0, -1, 0, 0, 0)
        base = fit["joint"]
    else:
        base = fit["sources"]["Sun"]
    count = links = 0
    ratios = {}
    for rec in base["branches"]:
        if not rec.get("models"):
            continue
        require(rec["reference"] == "Sun" and not rec["zero"])
        models = []
        for model in rec["models"]:
            coeff = {k: Q(x) for k, x in model["calibration"].items()}
            require(all(abs(v) <= 1 for v in coeff.values()))
            x = tuple(map(Q, model["axis"]))
            x += (coeff["nuclear"] * x[0],)
            g, d = Q(model["universal"]), Q(model["denominator"])
            amplitudes = {s: g + dot(row, x) for s, row in q.items()}
            correction = (x[1] * coeff["solar"] + x[0] * coeff.get("matter", 0)) / 10000
            amplitudes["Sun"] += correction
            require(d > 0 and amplitudes["Sun"] == d)
            responses = {k: dot(a[k], x) for k in bands}
            require(
                all(
                    lo * d <= responses[k] * amplitudes[src[k]] <= hi * d
                    for k, (lo, hi) in bands.items()
                )
            )
            for k, t in coeff.items():
                ratios.setdefault(k, []).append(t if k == "nuclear" else t / 10000)
            models.append((x, d, responses, amplitudes))
            count += 1
        for i, j in rec["segments"]:
            links += 1
            x, d, f, p = models[i]
            w, e, h, b = models[j]
            require(x[0] * w[0] > 0 and x[1] * w[1] > 0)
            for k, (lo, hi) in bands.items():
                s = src[k]

                # Minimize the two quadratics by their stationary points,
                # independently of the engine's Bernstein condition.
                def gap(t, k=k, s=s, d=d, e=e, f=f, h=h, p=p, b=b, level=lo):
                    return ((1 - t) * f[k] + t * h[k]) * ((1 - t) * p[s] + t * b[s]) - level * (
                        (1 - t) * d + t * e
                    )

                nonnegative(gap)
                nonnegative(lambda t, gap=gap, hi=hi: -gap(t, level=hi))
    require(count and links)
    gaps = {}
    for k, v in ratios.items():
        a, b = extent(base["parameters"]["inner"][k])
        lo, hi = extent(base["parameters"]["outer"][k])
        require(lo <= a == min(v) and hi >= b == max(v))
        gaps[k] = str(max(a - lo, hi - b))
    return {"models": count, "segments": links, "gaps": gaps}


def controls(results):
    raw = direct(results)
    tested = {name: paths(results[name]) for name in ("survey", "chosen", "precise", "mixed")}
    tested["clock"] = paths(results["clock"], joint=True)

    def width(r, k):
        a, b = extent(results[r]["intervals"]["outer"][k])
        return b - a

    def diameter(r, key):
        a, b = extent(results[r]["intervals"][key]["outer"]["solar"])
        return b - a

    gains = {k: str(width("survey", k) / width("chosen", k)) for k in ("optical", "optical@solar")}
    gains["calibration"] = str(diameter("clock", "parameters") / diameter("clock", "conditional"))
    return {"direct": raw, "checks": tested, "ratios": gains}
