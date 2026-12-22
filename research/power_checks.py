"""Rebuild reports, check all overlap witnesses by a second forced solve, verify Lean."""

import argparse
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path

import sympy as sp

from physics_cas import lab, power, workflow
from physics_cas.drive_models import check
from physics_cas.lean import verify
from physics_cas.power_lean import LEMMAS, certificate
from physics_cas.synthesis_lean import THEOREM

from .power_inputs import FREQUENCIES, ROOT, TRIPLE, rebuild, simulate

LEAN = ("opened", "reverse", "phase")
PAIR = "axion|gravity"
solve = lru_cache(maxsize=256)(simulate)


def overlap(spec, trial):
    """Check both calibrations at the same reading with the original forced equations."""
    w = trial["pairs"][PAIR]
    check(w["status"] == "overlap")
    C, m = map(Q, w["parameters"])
    check(Q(1, 32) <= C <= Q(3, 32) and 0 <= m <= Q(1, 8))
    pars = list(map(Q, w["calibration"]["point"]))
    check(set(trial["points"]) == set(w["common"]))
    for i, kind in enumerate(("axion", "gravity")):
        loss = spec["models"][kind]["loss"][1][1]
        for key, y in w["common"].items():
            device, _, z, e, _ = spec["points"][key]
            k = 2 * (i * len(w["detectors"]) + w["detectors"].index(device))
            g, b = pars[k : k + 2]
            check(Q(1, 2) <= g <= 2 and 0 <= b <= 100)
            check(abs(g * solve(kind, z, loss, C, m) + b - Q(y)) <= Q(e))


def validate(reports):
    r = reports["plan"]
    plan = r["plan"]
    check(plan["selected"] == TRIPLE and len(plan["trials"]) == 15)
    check(
        r["structure"][PAIR]["power"]["slices"]["1"]
        == {
            "status": "separated",
            "count": 9,
            "minor": "(x1 + 1)**2/8",
            "nonnegative": ["x1"],
            "rows": [0, 8, 6],
        }
    )
    rule = r["contrasts"][PAIR]
    check(rule["weights"] == {"blue": 5, "low": -4, "red": -1} and rule["noise"] == "1")
    observed = {}
    for key, i in (("opened", 1), ("reverse", 0)):
        readings = reports[key]["input"]["opened"]
        value = sum(Q(readings[k]) * w for k, w in rule["weights"].items())
        check((-1) ** i * value >= Q(rule["margins"][i]) > 0)
        observed[key] = str(value)
    counts = {}
    for name in ("plan", "lossy", "split"):
        item = reports[name]
        counts[name] = 0
        for trial in item["plan"]["trials"]:
            if name == "plan" and trial["points"] == TRIPLE:
                check(trial["separated"] == [PAIR])
                continue
            overlap(item["input"], trial)
            counts[name] += 1
    check(counts == {"plan": 14, "lossy": 16, "split": 16})
    for key, truth in (("opened", "gravity"), ("reverse", "axion")):
        v = reports[key]
        check(v["plan"] == plan and v["forecasts"] == r["forecasts"])
        for name, d in v["validation"].items():
            check(d["status"] == ("witness" if name == truth else "excluded"))
            if name == truth:
                g, b = map(Q, d["calibration"]["point"])
                for k, y in v["input"]["opened"].items():
                    check(abs(g * solve(truth, FREQUENCIES[k]) + b - Q(y)) <= Q(1, 10))
    check(not reports["blind"]["plan"]["selected"])
    phase = reports["phase"]
    check(phase["plan"]["selected"] == ["phase"])
    s = phase["structure"]["backward|forward"]
    check(s["power"]["identity"] and not s["real"]["identity"])
    real = {}
    for name, sign in (("backward", -1), ("forward", 1)):
        w = sp.I * sp.sqrt(5)
        d = 3 + w**2 + w / 4
        a = sp.Matrix([[d, 1 + sign * w], [1 - sign * w, d]])
        h = sp.simplify((a.inv() * sp.Matrix([1, 0]))[1])
        real[name] = str(Q(sp.re(h)))
        check(phase["forecasts"][name]["phase"]["signal"] == [real[name]] * 2)
        check(
            phase["forecasts"][name]["power5"]["signal"]
            == [str(Q(sp.simplify(h * sp.conjugate(h))))] * 2
        )
    check(real == {"backward": "624/883", "forward": "-688/2649"})
    signals = {
        k: {name: str(solve(name, z)) for name in ("gravity", "axion")}
        for k, z in FREQUENCIES.items()
    }
    return {
        "independent_overlap_checks": counts,
        "real_at_five": real,
        "center_power": signals,
        "contrast": observed,
    }


def main(out, lean):
    studies, _ = rebuild()
    reports = {}
    for name, spec in studies.items():
        path = out / (name + ".json")
        lab.write_file(path, lab.encode(power.study(spec)))
        reports[name] = power.audit(power.replay(path))
    lab.write_file(out / "controls.json", lab.encode(validate(reports)))
    joined = workflow.run(ROOT / "workflow/power.toml")
    for name in ("plan", "opened", "reverse"):
        check(lab.encode(joined["results"][name]) == lab.encode(reports[name]))
    lab.write_file(out / "power.json", lab.encode(joined))
    for name in LEAN:
        source = certificate(reports[name])
        if lean:
            print("LEAN_VERIFIED", name, verify(source, theorem=THEOREM, also=LEMMAS), flush=True)
        lab.write_file(out / (name + ".lean"), source)
    print("POWER_CHECKS_OK")


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("out", type=Path)
    p.add_argument("--verify", action="store_true")
    a = p.parse_args()
    main(a.out, a.verify)
