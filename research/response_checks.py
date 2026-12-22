"""Study 041. Independent forcing, cross-engine replay and polarity controls."""

import argparse
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import lab, response, workflow
from physics_cas.drive_models import check
from physics_cas.lean import verify
from physics_cas.response_lean import LEMMAS, certificate
from physics_cas.synthesis_lean import THEOREM

from .response_inputs import POINTS, ROOT, rebuild, simulate

LEAN = ("opened", "reverse", "fixed", "tilted")


def validate(r):
    plan = r["plan"]
    template = plan["structure"]["axion|gravity"]
    check(template["global"]["status"] == "impossible")
    check(template["lines"]["cone"]["0"]["status"] == "witness")
    check(template["lines"]["cone"]["1"]["status"] == "impossible")
    check(plan["structure"]["gravity|hidden"]["global"]["status"] == "identity")
    check(plan["poles"] == {"dark": ["hidden"], "near": ["axion"]})
    check(plan["models"]["hidden"]["order"] == 2 and plan["models"]["hidden"]["fields"] == 3)
    check(plan["plan"]["selected"] == ["blue", "red"] and len(plan["plan"]["trials"]) == 9)
    for i, trial in enumerate(plan["plan"]["trials"]):
        check(trial["pairs"]["gravity|hidden"]["status"] == "overlap")
        for label in ("axion|gravity", "axion|hidden"):
            check(
                trial["pairs"][label]["status"]
                == ("separated" if i == plan["plan"]["choice"] else "overlap")
            )
    for rec in plan["extension"].values():
        check(rec["status"] == "excluded" and rec["nonnegative"] == ["m"])
        check(len(rec["trials"][-1]["branches"]) == 4)
    check(
        r["fixed"]["structure"]["axion|gravity"]["discovered"]
        == [{"z": "q", "multiplicity": 1}, {"z": "q + 1/32", "multiplicity": 1}]
    )
    check(not r["wide"]["plan"]["selected"])
    check(r["oscillator"]["structure"]["feedback|simple"]["global"]["status"] == "identity")
    check(r["tilted"]["plan"]["selected"] == ["low"])
    for name in ("opened", "reverse"):
        record = r[name]
        check(record["plan"] == plan["plan"] and record["forecasts"] == plan["forecasts"])
        for key, v in record["validation"].items():
            check(
                v["status"]
                == ("witness" if (name == "reverse") == (key == "axion") else "excluded")
            )
    physical = {}
    for label in POINTS:
        physical[label] = {}
        for kind in ("gravity", "axion"):
            x = simulate(label, kind)
            raw = r["fixed"]["models"][kind]["signals"][label]
            check(Q(raw["top"]) / Q(raw["bottom"]) == x)
            physical[label][kind] = str(x)
    # Analytic inversion of the single-frequency matching conditions.
    matches = {}
    for label in ("blue", "red", "cold", "warm"):
        q, z = map(Q, POINTS[label][:2])
        C = q / (16 * (z - Q(1, 32)))
        m = C / 2
        check(Q(1, 32) <= C <= Q(3, 32) and m >= 0)
        check((q + m - z) / ((q - z) * (q + m - z) - C * z) == simulate(label, "gravity"))
        matches[label] = {"g_squared": str(C), "m_squared": str(m)}
    return {"forcing": physical, "single_point_aliases": matches}


def main(out, lean):
    studies, _ = rebuild()
    results = {}
    for name, spec in studies.items():
        p = out / (name + ".json")
        lab.write_file(p, lab.encode(response.study(spec)))
        results[name] = response.audit(response.replay(p))
    lab.write_file(out / "controls.json", lab.encode(validate(results)))
    joined = workflow.run(ROOT / "workflow/response.toml")
    for name in ("plan", "opened", "reverse"):
        check(lab.encode(joined["results"][name]) == lab.encode(results[name]))
    lab.write_file(out / "response.json", lab.encode(joined))
    for name in LEAN:
        text = certificate(results[name])
        if lean:
            print("LEAN_VERIFIED", name, verify(text, theorem=THEOREM, also=LEMMAS), flush=True)
        lab.write_file(out / (name + ".lean"), text)
    print("RESPONSE_CHECKS_OK")


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("out", type=Path)
    p.add_argument("--verify", action="store_true")
    a = p.parse_args()
    main(a.out, a.verify)
