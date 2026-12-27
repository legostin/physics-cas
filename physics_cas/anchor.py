"""Transfer a bound on a quadratic measurement to the drift-free rate of another."""

import json
from fractions import Fraction as Q
from math import isqrt

from . import anchor_geometry, anchor_speed, lab
from .anchor_geometry import check
from .calibrate import display
from .expressions import symbols
from .levels_models import number

FORMAT = "physics-cas/anchor/1"


def minimum(s, b, d):
    """Solve s <= sqrt(b W) + d W. Round down, even at a repeated root."""
    check(s >= 0 and b >= 0 and d >= 0)
    if s == 0:
        return Q(0)
    if not b and not d:
        return None
    delta = b * (b + 4 * d * s)
    u = 10**30
    root = Q(1 + isqrt((delta.numerator * u**2 - 1) // delta.denominator), u) if delta else Q(0)
    z = 2 * s * s / (b + 2 * s * d + root)
    check(d * z <= s and (s - d * z) ** 2 >= b * z)
    return z


def strong(s, b, d, w):
    return s > d * w and (s - d * w) ** 2 > b * w


def segment(row, span, variation, low, high):
    check(isinstance(row, list) and len(row) == 3)
    l, h, limit = map(number, row)
    check(l <= h and limit >= 0)
    center = (l + h) / 2
    radius = (h - l) / 2
    gap = max(abs(x - center) for x in span)
    delay = gap + (1 + 2 * variation * high / low) * radius
    return {
        "time": str(center),
        "radius": str(radius),
        "distance": str(gap),
        "buffer": str(delay),
        "size2": str(limit / low),
        "limit": str(limit),
    }


def test(segments, params, clock, law):
    check(
        isinstance(params, dict)
        and {"unit", "fraction"}
        <= params.keys()
        <= {"unit", "fraction", "variation", "losses", "floor"}
        and isinstance(segments, dict)
        and 1 <= len(segments) <= 128
    )
    symbols(list(segments))
    n = params.get("losses", 0)
    unit, f, variation = map(
        number, (params["unit"], params["fraction"], params.get("variation", 1))
    )
    check(type(n) is int and 0 <= n <= 2 and n < len(segments))
    floor = number(params.get("floor", 0))
    check(unit > 0 and f >= 0 and variation >= 1 and floor >= 0)
    low, high, norm = (Q(law[k]) for k in ("lower", "upper", "norm"))
    span = list(map(Q, clock["span"]))
    if low <= 0:
        for row in segments.values():
            segment(row, span, variation, Q(1), Q(1))
        return {"status": "unresolved", "reason": "no_positive_bound"}
    rows = {k: segment(v, span, variation, low, high) for k, v in sorted(segments.items())}
    levels = []
    for record in clock["levels"]:
        slope = Q(record["slope"])
        potential = 2 * floor * slope / norm if norm else Q(0)
        bounds = {}
        for key, item in rows.items():
            b, d = Q(item["size2"]), Q(item["buffer"])
            value = minimum(slope, b * norm**2, d * norm)
            reject = strong(slope, b * norm**2, d * norm, unit * f)
            bounds[key] = (reject, value is None, value)
        order = sorted(bounds, key=lambda k: bounds[k], reverse=True)
        results = []
        for q in range(n + 1):
            support = order[: q + 1]
            reject = all(bounds[k][0] for k in support)
            finite = [bounds[k][2] for k in support if bounds[k][2] is not None]
            anchor = min(finite, default=None)
            value = None if anchor is None else max(potential, anchor)
            results.append(
                {
                    "losses": q,
                    "support": support,
                    "anchor_lower": str(anchor) if anchor is not None else None,
                    "anchor_reject": reject,
                    "energy_lower": str(value) if value is not None else None,
                    "fraction_lower": str(value / unit) if value is not None else None,
                    "status": "refuted" if reject or potential > unit * f else "unresolved",
                }
            )
        levels.append(
            {
                "clock_losses": record["losses"],
                "slope": str(slope),
                "potential_lower": str(potential),
                "tests": results,
            }
        )
    return {
        "variation": str(variation),
        "budget": str(unit * f),
        "floor": str(floor),
        "segments": rows,
        "levels": levels,
        "status": levels[-1]["tests"][-1]["status"],
    }


def study(spec):
    check(
        isinstance(spec, dict)
        and spec.keys() <= {"geometry", "pair", "dormant", "law", "clock", "segments", "energy"}
        and ("geometry" in spec) != ("law" in spec)
        and ("segments" in spec) == ("energy" in spec)
        and ("clock" in spec or "segments" not in spec)
    )
    r = {"format": FORMAT, "input": spec, "status": "forecast"}
    if "geometry" in spec:
        check("pair" in spec)
        gen = anchor_geometry.generate(spec["geometry"], spec["pair"], spec.get("dormant", 0))
        r["generator"] = gen
        r["law"] = {k: gen[k] for k in ("lower", "upper", "norm")}
        if gen["status"] != "positive":
            r["status"] = "unresolved"
    else:
        check(not {"pair", "dormant"} & spec.keys())
        v = spec["law"]
        check(isinstance(v, dict) and v.keys() == {"lower", "upper", "norm"})
        l, h, m = (number(v[k]) for k in ("lower", "upper", "norm"))
        check(0 < l <= h and m >= 0)
        r["law"] = {"lower": str(l), "upper": str(h), "norm": str(m)}
    if "clock" in spec:
        clock = anchor_speed.analyze(spec["clock"])
        r["clock"] = clock
        if "segments" in spec:
            r["test"] = test(spec["segments"], spec["energy"], clock, r["law"])
            r["status"] = r["test"]["status"]
    return r


def observe(parent, data):
    check(
        isinstance(data, dict)
        and data.keys() in ({"clock"}, {"segments", "energy"}, {"clock", "segments", "energy"})
        and parent["status"] == "forecast"
        and not (data.keys() & parent["input"].keys())
    )
    return study(parent["input"] | data)


def generate(parent, data):
    from . import reciprocity

    check(
        parent["format"] == reciprocity.FORMAT
        and parent["status"] == "forecast"
        and parent["input"].keys() == {"geometry"}
        and isinstance(data, dict)
        and {"source", "pair"} <= data.keys() <= {"source", "pair", "dormant"}
    )
    raw = parent["input"]["geometry"]
    src = raw["source"]
    check(data["source"] in (src if isinstance(src, list) else [src]))
    return study(
        {
            "geometry": raw | {"source": data["source"]},
            "pair": data["pair"],
            "dormant": data.get("dormant", 0),
        }
    )


def audit(report):
    check(
        isinstance(report, dict) and report.get("format") == FORMAT and "input" in report,
        "Нужен отчёт anchor",
    )
    r = study(report["input"])
    check(lab.encode(r) == lab.encode(report), "Отчёт anchor не воспроизводится")
    return r


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(r):
    print("Отклик на квадрат поля", display(r["law"]["lower"]), display(r["law"]["upper"]))
    if "generator" in r:
        g = r["generator"]
        print(g["source"], g["pair"], "дополнительных полей", g["dormant"], g["status"])
    if "clock" in r:
        print("Необходимая скорость", display(r["clock"]["levels"][-1]["slope"]))
    if r.get("test", {}).get("levels"):
        t = r["test"]["levels"][-1]["tests"][-1]
        s = t["fraction_lower"]
        print(
            "Нижняя граница доли энергии", display(s) if s is not None else "нет конечного решения"
        )
        print("Опорные отрезки", ", ".join(t["support"]))
    print("Статус", r["status"])


def main(argv):
    from . import anchor_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "anchor",
        "Проверка энергии общего поля по двум различным временным рядам",
        study=study,
        observe=observe,
        audit=audit,
        replay=replay,
        summary=summary,
        proofs=anchor_lean,
    )
