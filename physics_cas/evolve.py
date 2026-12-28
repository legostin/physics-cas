"""Transfer finite-time nonlinear oscillator bounds to measured signal windows."""

import json
from dataclasses import replace
from fractions import Fraction as Q

from . import lab, relay, relay_fit, vacuum
from .evolve_bounds import certify
from .evolve_model import compile_model
from .levels_models import number
from .mixing_cover import check
from .mixing_wave import Wave

FORMAT = "physics-cas/evolve/1"


def trace(wave, left, right, tol, error):
    """A uniform tube widens both outer enclosures and inner witnesses."""
    v = relay_fit.trace(wave, left, right, tol)
    return relay_fit.Extrema(v.lo - error, v.hi + error, v.a + error, v.b - error)


def channel(wave, meta, horizon, tol, error):
    check(isinstance(meta, dict) and meta.keys() == {"rows", "response", "gate", "level"})
    gate, c = map(number, (meta["gate"], meta["response"]))
    check(gate >= 0 and c != 0 and meta["level"] in ("fixed", "free"))
    rows = relay.readings(meta["rows"])
    ref = wave.reference
    check(
        all(ref - horizon <= r.l <= r.r <= ref + horizon for r in rows.values()),
        "Окно выходит за пределы проверенного времени",
    )
    if meta["level"] == "free":
        wave = replace(wave, offset=Q(0), drift=Q(0))
    else:
        check(c == 1)
    z = {k: trace(wave, r.l, r.r, tol, error).transform(c) for k, r in rows.items()}
    out = {"count": len(rows), "gate": str(gate), "level": meta["level"]}
    if meta["level"] == "free":
        zeros = {k: relay_fit.Extrema(Q(0), Q(0), Q(0), Q(0)) for k in rows}
        control = relay_fit.decision(rows, zeros, [], every=True)
        base = Q(control["required"][0])
        report = relay_fit.decision(rows, z, sorted({gate, base}), every=True)
        return out | {
            "constant": control,
            "fit": report,
            "status": report["gates"][str(gate)]["status"],
        }
    margin = []
    miss = []
    for k, r in rows.items():
        interval = r.gate(gate)
        margin.append((min(z[k].lo - interval.low, interval.high - z[k].hi), k))
        miss.append((max(interval.low - z[k].a, z[k].b - interval.high), k))
    lower, i = min(margin)
    upper, j = max(miss)
    check(lower <= -upper)
    return out | {
        "all_margin": [str(lower), str(-upper)],
        "active": [i, j],
        "status": "possible" if lower >= 0 else "refuted" if upper > 0 else "unresolved",
    }


def study(spec):
    if isinstance(spec, dict) and "models" in spec:
        from .evolve_plan import research

        return research(spec, study, FORMAT)
    check(
        isinstance(spec, dict)
        and {"potential", "initial", "horizon", "padding"}
        <= spec.keys()
        <= {"potential", "initial", "horizon", "padding", "channels", "tolerance"}
    )
    model = compile_model(spec["potential"])
    horizon = number(spec["horizon"])
    padding = number(spec["padding"])
    tol = number(spec.get("tolerance", "1/1000"))
    check(0 < tol <= 1)
    run = certify(model, spec["initial"], horizon, padding)
    out = {"format": FORMAT, "input": spec, "potential": model.record(), "orbit": run}
    status = {
        "inside": "bounded" if run["status"] == "bounded" else "unresolved",
        "outside": "refuted",
        "open": "unresolved",
    }[run["energy"]["status"]]
    if "channels" in spec:
        check(run["status"] == "bounded", "Не доказана требуемая точность траектории")
        wave = Wave.load(run["reference"])
        table = spec["channels"]
        scores = {
            k: channel(wave, table[k], horizon, tol, Q(run["total_error"]))
            for k in relay.named(table, 8)
        }
        out["channels"] = scores
        if any(row["status"] == "refuted" for row in scores.values()):
            status = "refuted"
        elif status == "bounded":
            status = (
                "compatible"
                if all(row["status"] == "possible" for row in scores.values())
                else "unresolved"
            )
    return out | {"status": status}


def generate(parent, request):
    check(
        parent.get("format") == vacuum.FORMAT
        and isinstance(request, dict)
        and "sector" in request
        and "potential" not in request
    )
    sector = request["sector"]
    check(isinstance(sector, dict) and "source" not in sector)
    return study(
        {k: v for k, v in request.items() if k != "sector"}
        | {"potential": {"sector": sector | {"source": parent["input"]}}}
    )


def join(parents, calendar):
    models = {}
    for k, r in parents.items():
        check(r.get("format") == FORMAT and "orbit" in r)
        check(r["status"] in ("bounded", "compatible"), "Гипотеза не прошла исходные проверки")
        models[k] = {a: b for a, b in r["input"].items() if a != "channels"}
    return study({"models": models, "calendar": calendar})


def observe(parent, extra):
    if "plan" in parent:
        check(
            "readings" not in parent["input"]
            and isinstance(extra, dict)
            and extra.keys() == {"readings"}
        )
        return study(parent["input"] | extra)
    check(
        "channels" not in parent["input"]
        and isinstance(extra, dict)
        and extra.keys() == {"channels"}
    )
    return study(parent["input"] | extra)


def audit(report):
    check(isinstance(report, dict) and report.get("format") == FORMAT and "input" in report)
    z = study(report["input"])
    check(lab.encode(z) == lab.encode(report), "Не воспроизводится динамика")
    return z


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(report):
    if "plan" in report:
        print("Центры окон", *report["plan"]["times"])
        print("Зазор", report["plan"]["gap"], "итог", report["status"])
        if "consistent" in report:
            print("Согласуются", *report["consistent"])
        return
    r = report["orbit"]
    print("Опорные периоды", r["reference"]["fast"], r["reference"]["slow"])
    print("Энергия", r["energy"]["status"], "граница траектории", r["status"])
    if "total_error" in r:
        print("Максимальная ошибка сигнала", r["total_error"])
    for k, z in report.get("channels", {}).items():
        print(k, z["count"], z["status"])
    print("Итог", report["status"])


def main(argv):
    from . import evolve_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "evolve",
        "Проверка нелинейных осцилляторов на всём времени наблюдений",
        study=study,
        observe=observe,
        audit=audit,
        summary=summary,
        replay=replay,
        proofs=evolve_lean,
    )
