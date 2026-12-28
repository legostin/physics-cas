"""Reproduce 079 on aggregate contrasts. Use --source separately for the 94 older rows."""

import argparse
import json
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import lab, mixing_lean, workflow
from physics_cas.lean import verify
from physics_cas.mixing_cover import check
from physics_cas.synthesis_lean import THEOREM

from .mixing_audit import check_cover
from .mixing_gravity import mission
from .mixing_inputs import CASES, FLOW, ROOT, SUPPORT, WAVES, addition, load, trial
from .mixing_plan import frozen
from .tone_source import HASH

KEYS = [
    "toy",
    "demo",
    "changed",
    "small",
    "free",
    "calibration",
    "period",
    "tolerance",
    "a",
    "a_more",
    "b",
    "b_more",
    "wide",
    "wide_more",
    "early",
    "early_more",
    "jump",
    "jump_more",
    "loose",
    "loose_more",
    "full",
    "full_more",
    "north",
    "north_more",
    "south",
    "south_more",
    "mild",
    "mild_more",
    "peaks",
    "weak",
]
PROOFS = [
    "demo",
    "small",
    "calibration",
    "period",
    "tolerance",
    "a_more",
    "b_more",
    "north_more",
    "early",
    "jump",
    "peaks",
    "weak",
]


def validate(results):
    forecast = frozen()
    check(set(forecast["models"]) == {"a", "b"})
    source = json.loads((ROOT / "reports/mixing/source.json").read_text())
    check(source["contrasts"] == SUPPORT and source["ptb"] == 94 and source["sha256"] == HASH)
    check(
        source["alternatives"]["count"] == 102 and Q(source["alternatives"]["fourier_margin"]) > 0
    )
    check(
        Q(source["alternatives"]["constant"]) > Q("3.6")
        and Q(source["alternatives"]["line"]) > Q("2.5")
    )
    check(load("check") == addition())
    audits = {}
    tests = {}
    for name, (j, t, k) in CASES.items():
        r = results[name]
        spec = r["input"]
        check(r["status"] == "refuted" and spec["law"]["period"] == t and spec["jump"] == j)
        check(
            [v["by"] for _, v in sorted(r["models"].items())]
            == ["speed", "speed", "cover", "cover"]
        )
        audits[name] = check_cover(r) | {"k": str(k)}
    for name in WAVES:
        check(results[name]["input"] == trial(name))
        rec = source["trials"][name]
        check(sum(rec["counts"].values()) == 98 and Q(rec["minimum"]["some"]) > 0)
        check((Q(rec["minimum"]["all"]) > 0) == (rec["status"] == "all"))
        rows = results[name + "_more"]["rows"]
        net = [v for k, g in rows.items() if k != "Srnew" for v in g.values()]
        check(len(net) == 3)
        sr = rows["Srnew"]["laserTwo"]
        tests[name] = {
            "satellite": mission(name),
            "network": [x["status"] for x in net],
            "late": sr["status"],
            "late_range": sr["range"],
            "clock": rec["status"],
        }
    check(tests["north"]["network"] == ["all"] * 3 and tests["north"]["late"] == "refuted")
    check(tests["south"]["network"] == ["refuted"] * 3 and tests["south"]["late"] == "all")
    good = [
        k
        for k, v in tests.items()
        if v["network"] == ["all"] * 3 and v["late"] == v["clock"] == "all"
    ]
    check(good == ["a", "b", "wide"])
    return {
        "cover": audits,
        "trajectories": tests,
        "all_102_at_two": good,
        "matrices": sum(r["matrices"] for r in audits.values()),
    }


def run(folder, lean=False):
    from .mixing_figure import figure

    flow = workflow.run(FLOW)
    r = flow["results"]
    checks = validate(r)
    lab.write_file(folder / "mixing.json", lab.encode(flow))
    lab.write_file(folder / "controls.json", lab.encode(checks))
    lab.write_file(folder / "bounds.svg", figure(r))
    for k in KEYS:
        lab.write_file(folder / f"{k}.json", lab.encode(r[k]))
    for k in PROOFS:
        proof = mixing_lean.certificate(r[k])
        lab.write_file(folder / f"{k}.lean", proof)
        if lean:
            print(k, verify(proof, theorem=THEOREM, also=mixing_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("folder", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    run(args.folder, args.verify)
