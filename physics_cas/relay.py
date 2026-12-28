"""Test fixed transducer responses on new series; diagnose the response after opening."""

import json
from dataclasses import replace
from fractions import Fraction as Q

from . import lab
from . import relay_fit as fit
from .calibrate import display
from .expressions import symbols
from .holdout_rows import Reading
from .levels_models import number
from .mixing_wave import Wave
from .relay_fit import check

FORMAT = "physics-cas/relay/1"


def named(table, max_count):
    check(isinstance(table, dict) and 1 <= len(table) <= max_count)
    return sorted(map(str, symbols(list(table))))


def parse(spec):
    check(
        isinstance(spec, dict)
        and {"models", "profiles", "gates", "primary"}
        <= spec.keys()
        <= {"models", "profiles", "gates", "primary", "tolerance", "observations"}
    )
    check(isinstance(spec["gates"], list) and 1 <= len(spec["gates"]) <= 10)
    gates = list(map(number, spec["gates"]))
    k = number(spec["primary"])
    check(k in gates and gates == sorted(set(gates)) and gates[0] >= 0)
    tol = number(spec.get("tolerance", "1/1000"))
    check(tol > 0)
    waves = {}
    for name in named(spec["models"], 8):
        # Both the fitted intercept AND slope belong only to the originating series.
        waves[name] = replace(Wave.load(spec["models"][name]), drift=Q(0), offset=Q(0))
    profiles = {}
    for name in named(spec["profiles"], 8):
        links = spec["profiles"][name]
        profiles[name] = {key: number(links[key]) for key in named(links, 8)}
    labels = sorted(next(iter(profiles.values())))
    check(all(sorted(z) == labels for z in profiles.values()))
    return gates, k, tol, waves, profiles, labels


def readings(table):
    rows = {key: Reading.load(table[key]) for key in named(table, 256)}
    check(all(not r.inverse for r in rows.values()), "Используйте единицы принимающего прибора")
    return rows


def channel(rows, waves, coefficients, gates, k, tol):
    control = fit.analyze(fit.Signal(next(iter(waves.values())), Q(0)), rows, gates, tol)
    cases = {}
    ranges = {}
    for name, wave in waves.items():
        unit = fit.Signal(wave, Q(1))
        inv = fit.invert(unit, rows, k, tol)
        ranges[name] = inv.pop("extrema")
        compiled = {}
        for v in sorted(set(coefficients.values())):
            compiled[str(v)] = fit.analyze(replace(unit, response=v), rows, gates, tol)
        inv["extrema"] = ranges[name]
        cases[name] = {"fixed": compiled, "inferred": inv}
    diagnostics = {
        "adverse": fit.adverse(rows, ranges, Q(control["some"]["required"][0])),
        "nonnegative": fit.profile(rows, waves, ranges, tol, False),
        "nonnegative_affine": fit.profile(rows, waves, ranges, tol, True),
    }
    return {
        "null": control,
        "profiles": {name: str(v) for name, v in coefficients.items()},
        "models": cases,
        "after_opening": diagnostics,
    }


def fixed(c, name, profile):
    return c["models"][name]["fixed"][c["profiles"][profile]]


def joint(values):
    return (
        "refuted"
        if "refuted" in values
        else "possible"
        if "unresolved" not in values
        else "unresolved"
    )


def study(spec):
    gates, k, tol, waves, profiles, labels = parse(spec)
    out = {"format": FORMAT, "input": spec, "status": "forecast"}
    if "observations" not in spec:
        return out
    data = spec["observations"]
    check(named(data, 8) == labels)
    channels = {
        c: channel(
            readings(data[c]), waves, {p: row[c] for p, row in profiles.items()}, gates, k, tol
        )
        for c in labels
    }

    def status(test):
        return test["some"]["gates"][str(k)]["status"]

    states = {
        name: {p: joint([status(fixed(c, name, p)) for c in channels.values()]) for p in profiles}
        for name in waves
    }
    results = {x for d in states.values() for x in d.values()}
    verdict = (
        "possible"
        if "possible" in results
        else "unresolved"
        if "unresolved" in results
        else "refuted"
    )
    return out | {
        "channels": channels,
        "joint": states,
        "null": joint([status(c["null"]) for c in channels.values()]),
        "status": verdict,
    }


def observe(parent, extra):
    check(
        parent["status"] == "forecast"
        and isinstance(extra, dict)
        and extra.keys() == {"observations"}
        and "observations" not in parent["input"]
    )
    return study(parent["input"] | extra)


def generate(parent, extra):
    from . import mixing

    check(
        parent["format"] == mixing.FORMAT
        and parent["mode"] == "wave"
        and parent["status"] in ("all", "some", "forecast")
    )
    check(isinstance(extra, dict) and "models" not in extra and "observations" not in extra)
    return study(extra | {"models": {"source": parent["input"]["wave"]}})


def audit(report):
    check(isinstance(report, dict) and report.get("format") == FORMAT and "input" in report)
    new = study(report["input"])
    check(lab.encode(report) == lab.encode(new), "Проверка другого прибора не воспроизводится")
    return new


def replay(path):
    return audit(json.loads(path.read_text()))


def summary(report):
    if "channels" not in report:
        print("Прогноз для каналов", ", ".join(parse(report["input"])[-1]))
        return
    for key, c in report["channels"].items():

        def show(label, entry, key=key):
            print(
                key,
                label,
                "необходимый допуск от",
                display(entry["some"]["required"][0]),
                "достаточный до",
                display(entry["some"]["required"][1]),
            )

        show("контроль", c["null"])
        for name in c["models"]:
            for profile in c["profiles"]:
                show(name + " / " + profile, fixed(c, name, profile))
        if c["after_opening"]["adverse"]:
            print("Каждая ненулевая положительная смесь ухудшает допуск при общем уровне")
    print("Совместная проверка", report["status"], "контроль", report["null"])


def main(argv):
    from . import relay_lean, spectral_cli

    return spectral_cli.main(
        argv,
        "relay",
        "Проверка предсказаний в других приборах",
        study=study,
        observe=observe,
        audit=audit,
        summary=summary,
        replay=replay,
        proofs=relay_lean,
    )
