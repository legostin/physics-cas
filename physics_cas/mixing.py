"""Prove exclusions on continuous mass ranges, or check concrete two-mode hypotheses."""

import json
from fractions import Fraction as Q

from . import lab
from .alignment_spectrum import Disk, frequencies
from .calibrate import display
from .levels_models import number
from .mixing_bounds import hardest, limits, scenario
from .mixing_cover import TAU_LO, check, verify

FORMAT = "physics-cas/mixing/1"


def spectral(spec):
    """Necessary energy from the clock peaks alone. Valid for disks and vanishing lines."""
    check(spec.keys() == {"law", "spectrum", "rate", "scale"})
    r = spec["spectrum"]
    check(
        isinstance(r, dict)
        and {"frequencies", "readings"} <= r.keys() <= {"frequencies", "readings", "resolution"}
    )
    layout = frequencies(r["frequencies"], r.get("resolution", 0))
    check(layout["resolved"] and not layout["overlap"], "Нужны разделённые линии")
    check(isinstance(r["readings"], dict) and r["readings"].keys() == {"Xa", "Xb", "Xc"})
    period, e = limits(spec["law"])
    rate, scale = map(number, (spec["rate"], spec["scale"]))
    check(rate > 0 and scale > 0)
    u, v = (number(x) * rate for x in r["frequencies"])

    def band(z):
        return scale * max(Q(0), z.length(False) - z.radius), scale * (z.length(True) + z.radius)

    (a, A), (b, B), (c, _) = (band(Disk.read(r["readings"][k])) for k in ("Xa", "Xb", "Xc"))
    p = u * u * a + v * v * b
    # |C| determines the off-diagonal part. AM-GM survives even when
    # one or both of the second harmonics may vanish.
    floor = u * u * v * v * c * c
    if A * B:
        floor = max(floor, p * p * c * c / (4 * A * B))
    required = 4 * TAU_LO**4 * (p * p + floor)
    forbidden = period * u < 1 or required > e * e or (not A * B and p * c > 0)
    return {
        "rate": [str(u), str(v)],
        "demand_squared": str(required),
        "energy": str(e),
        "peaks": [str(item) for item in (a, A, b, B, c)],
        "status": "refuted" if forbidden else "unresolved",
    }


def study(spec):
    check(isinstance(spec, dict))
    head = {"format": FORMAT, "input": spec}
    if "wave" in spec:
        from .mixing_wave import evaluate

        return head | {"mode": "wave"} | evaluate(spec)
    if "spectrum" in spec:
        return head | {"mode": "spectrum"} | spectral(spec)
    table, turn, jump, generator, models = scenario(spec)
    out = head | {"mode": "cover", "turn": turn.facts(), "models": models}
    if generator is not None:
        out["generator"] = generator
    if "certificate" in spec:
        m = hardest(models)
        check("box" in m, "Нет области, которую проверяет сертификат")
        out["cover"] = verify(table, jump, m, spec["certificate"])
        # All other budgets are subsets of the tested one, even if their
        # enclosing frequency rectangles were rounded differently.
        for r in models.values():
            if r["status"] != "refuted":
                r.update(status="refuted", by="cover")
    out["status"] = (
        "refuted" if all(r["status"] == "refuted" for r in models.values()) else "unresolved"
    )
    return out


def observe(parent, extra):
    check(isinstance(extra, dict))
    if parent["mode"] == "wave":
        check(parent["status"] == "forecast" and extra.keys() == {"data"})
    else:
        check(
            parent["mode"] == "cover"
            and parent["status"] == "unresolved"
            and extra.keys() == {"certificate"}
        )
    return study(parent["input"] | extra)


def generate(parent, extra):
    from . import alignment, hierarchy, reciprocity

    check(isinstance(extra, dict))
    data = parent["input"]
    if parent["format"] == alignment.FORMAT:
        check(
            parent["mode"] == "spectral"
            and parent["status"] != "refuted"
            and extra.keys() == {"law", "scale", "rate"}
        )
        keys = ("Xa", "Xb", "Xc")
        check(all(k in data.get("readings", {}) for k in keys))
        r = {
            "frequencies": data["frequencies"],
            "resolution": data.get("resolution", 0),
            "readings": {k: data["readings"][k] for k in keys},
        }
        return study(extra | {"spectrum": r})
    if parent["format"] == reciprocity.FORMAT:
        check(data.keys() == {"geometry"} and "geometry" not in extra)
        return study(data | extra)
    check(
        parent["format"] == hierarchy.FORMAT
        and "series" in data["data"]
        and data.get("losses", 0) == 0
        and {"select", "turn"} <= extra.keys() <= {"select", "turn", "certificate"}
    )
    transferred = {k: data[k] for k in ("jump", "geometry", "law") if k in data}
    return study(
        transferred
        | {"data": {"observations": data["data"], "select": extra["select"]}}
        | {k: v for k, v in extra.items() if k != "select"}
    )


def audit(report):
    check(isinstance(report, dict) and report.get("format") == FORMAT and "input" in report)
    rebuilt = study(report["input"])
    check(lab.encode(rebuilt) == lab.encode(report), "Проверка смешанных мод не воспроизводится")
    return rebuilt


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(report):
    if report["mode"] == "cover":
        for name, model in report["models"].items():
            print(
                name, model["status"], model.get("by", ""), "энергия до", display(model["energy"])
            )
        if "cover" in report:
            c = report["cover"]
            print("Прямоугольников", c["leaves"], "положительно определённых матриц", c["matrices"])
    elif report["mode"] == "wave":
        print("Энергия до", display(report["energy"][1]))
        for g, rows in report.get("rows", {}).items():
            for k, r in rows.items():
                print(g, k, r["status"], "зазор", display(r["gap"]))
    else:
        print("Квадрат требуемого бюджета от", display(report["demand_squared"]))
    print("Статус", report["status"])


def main(argv):
    from . import mixing_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "mixing",
        "Две нормальные моды с произвольным смешиванием",
        study=study,
        observe=observe,
        audit=audit,
        summary=summary,
        replay=replay,
        proofs=mixing_lean,
    )
