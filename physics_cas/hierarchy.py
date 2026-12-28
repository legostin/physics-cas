"""Combine an amplitude floor with curvature to bound an entire frequency hierarchy."""

import json
from fractions import Fraction as Q
from math import isqrt

from . import budget_fit, lab
from . import hierarchy_fit as fit
from .budget import minimum_ratio
from .calibrate import display
from .hierarchy_fit import check
from .levels_models import number
from .tone_data import PI

FORMAT = "physics-cas/hierarchy/1"


def root(x):
    check(x >= 0)
    grid = 10**15
    return Q(isqrt(x.numerator * grid**2 // x.denominator), grid)


def evaluate(a, b, law, norm=Q(1)):
    """E bounds L*W in readout units. r is the full angular frequency ratio."""
    check(
        isinstance(law, dict)
        and {"gain", "fraction", "period"}
        <= law.keys()
        <= {"gain", "fraction", "period", "spread", "leak"}
    )
    gain, f, t = map(number, (law["gain"], law["fraction"], law["period"]))
    g, e = map(number, (law.get("spread", 1), law.get("leak", 0)))
    check(gain > 0 and 0 <= f <= 1 and t > 0 and g >= 1 and 0 <= e <= 1 and norm >= 0)
    full = gain * norm
    available = full * f
    demand = 8 * PI**2 * a / t**2

    def limit(energy):
        if not energy:
            return Q(1) if not b else None, Q(0)
        r = minimum_ratio(b / energy)
        return r, energy * (g / r + e)

    r, amplitude = limit(available)
    excluded = amplitude < demand or (not available and b > 0)
    cap = amplitude * t**2 / (8 * PI**2)
    # The smallest product L*W consistent with the two scalar inequalities.
    # Use a lower bisection endpoint when diagonal blocks are admitted.
    if not e:
        w = demand / g
        required = root(w * max(w, 2 * b - w))
    else:
        # Both are feasible. At the first endpoint the leakage alone
        # suffices, at the second a unit frequency ratio is admissible.
        low, hi = Q(0), min(demand / e, max(b, demand / (g + e)))
        for _ in range(96):
            mid = (low + hi) / 2
            if limit(mid)[1] < demand:
                low = mid
            else:
                hi = mid
        required = low
    if not available:
        period = None if a or b else Q(0)
    else:
        period = root(8 * PI**2 * a / amplitude)
    return {
        "norm": str(norm),
        "energy": str(available),
        "curvature_ratio": str(r) if r is not None else None,
        "amplitude_cap": str(cap),
        "period_lower": str(period) if period is not None else None,
        "energy_lower": str(required),
        "fraction_lower": str(required / full) if full else None,
        "spread_lower": str(max(1, (demand / available - e) * r)) if available else None,
        "leak_lower": str(max(0, demand / available - g / r)) if available else None,
        "status": "refuted" if excluded else "unresolved",
    }


def data(raw):
    check(isinstance(raw, dict))
    if "series" in raw:
        rows = fit.compile_rows(raw)
        cuts = fit.pairs(rows)
        curv = budget_fit.rank(fit.triples(rows))
    else:
        check(
            raw.keys() == {"pairs", "contrasts"}
            and all(isinstance(v, list) and len(v) <= 512 for v in raw.values())
        )
        rows = None
        cuts = [fit.Pair.load(v) for v in raw["pairs"]]
        check(len(cuts) == len({(c.i, c.j) for c in cuts}))
        curv = budget_fit.rank(budget_fit.Witness.parse(z) for z in raw["contrasts"])
    return rows, cuts, curv


def study(spec):
    check(
        isinstance(spec, dict)
        and {"data", "jump"}
        <= spec.keys()
        <= {"data", "jump", "law", "losses", "geometry", "frontier"}
    )
    n = spec.get("losses", 0)
    jump = None if spec["jump"] == "free" else number(spec["jump"])
    check(type(n) is int and 0 <= n <= 2 and (jump is None or jump >= 0))
    rows, cuts, curv = data(spec["data"])
    levels = fit.analyze(cuts, curv, jump, n, rows)
    report = {
        "input": spec,
        "format": FORMAT,
        "mode": "series" if rows is not None else "contrasts",
        "levels": levels,
        "status": "forecast",
    }
    if rows is not None:
        report["rows"] = [list(r[-2:]) for r in rows]
    check(type(spec.get("frontier", False)) is bool)
    if spec.get("frontier"):
        report["frontier"] = {
            k: fit.frontier(cuts, s) for k, s in (("positive", 1), ("negative", -1))
        }
    generator = None
    norms = {"law": Q(1)}
    if "geometry" in spec:
        from .reciprocity_modes import generate

        _, generator = generate(spec["geometry"])
        report["generator"] = generator
        norms = {k: max(abs(Q(v)) for v in d["clock"]) for k, d in generator["profiles"].items()}
    if "law" in spec:
        thresholds = {}
        for entry in levels:
            a, b = Q(entry["amplitude"]["lower"]), Q(entry["curvature"]["lower"])
            models = {k: evaluate(a, b, spec["law"], v) for k, v in norms.items()}
            entry["models"] = models
            if entry["losses"] == 0:
                for m in models.values():
                    key = m["amplitude_cap"]
                    if key not in thresholds:
                        thresholds[key] = fit.calibration(cuts, Q(key), rows)
            entry["status"] = (
                "refuted"
                if all(r["status"] == "refuted" for r in models.values())
                else "unresolved"
            )
        report["calibration"] = thresholds
        report["status"] = levels[-1]["status"]
    return report


def observe(parent, extra):
    check(parent["status"] == "forecast" and isinstance(extra, dict) and extra.keys() == {"law"})
    return study(parent["input"] | extra)


def generate(parent, extra):
    from . import holdout, reciprocity

    check(isinstance(extra, dict))
    if parent["format"] == reciprocity.FORMAT:
        check(
            parent["status"] == "forecast"
            and parent["input"].keys() == {"geometry"}
            and "geometry" not in extra
        )
        return study(extra | parent["input"])
    check(parent["format"] == holdout.FORMAT and "data" not in extra)
    raw = parent["input"]
    check("series" in raw)
    to_fit = {"series": raw["series"], "multiplier": raw["primary"]}
    if "scale" in raw:
        to_fit["scale"] = raw["scale"]
    return study(extra | {"data": to_fit})


def audit(report):
    check(isinstance(report, dict) and report.get("format") == FORMAT and "input" in report)
    r = study(report["input"])
    check(lab.encode(report) == lab.encode(r), "Проверка иерархии не воспроизводится")
    return r


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(report):
    for item in report["levels"]:
        print(
            "Потерь",
            item["losses"],
            "минимальная амплитуда",
            display(item["amplitude"]["lower"]),
            "кривизна от",
            display(item["curvature"]["lower"]),
        )
        for k, v in item.get("models", {}).items():
            print(
                k,
                "нижняя граница периода",
                display(v["period_lower"]) if v["period_lower"] is not None else "нет решения",
                "предел амплитуды",
                display(v["amplitude_cap"]),
                v["status"],
            )
    print("Статус", report["status"])


def main(argv):
    from . import hierarchy_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "hierarchy",
        "Совместная граница амплитуды и кривизны для нескольких серий",
        study=study,
        observe=observe,
        audit=audit,
        summary=summary,
        replay=replay,
        proofs=hierarchy_lean,
    )
