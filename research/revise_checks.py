"""Reproduce study 062 and compare independent linear algebra with the LP predictions."""

import argparse
import tomllib
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import lab, revise_lean, workflow
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from . import campaign_inputs as campaign
from .latent_inputs import FILES
from .revise_crosscheck import crosscheck, require
from .revise_inputs import ID, SHA, inputs

ROOT = Path(__file__).resolve().parents[1]
LEAN = ("charged", "tested", "six")


def controls(results):
    pre = results["predict"]
    post = results["tested"]
    require(pre["input"] | inputs()["test"] == post["input"])
    require("reading" not in pre["input"] and "forecast" not in results["learn"]["input"])
    require(pre["tested"] == ["TW"] and set(results["six"]["results"]) == {"TW"})
    tw = post["results"]["TW"]
    require(pre["results"]["TW"]["sparse"] == tw["sparse"])
    first = Q(tw["layers"]["degree2"]["minimum"])
    refit = results["six"]["results"]["TW"]
    four = Q(refit["frontier"]["minimum"])
    five = Q(refit["layers"]["degree2"]["minimum"])
    require(five == first < four < Q("0.14") and refit["frontier"]["sample"]["coupling"])
    for model in [*post["results"].values(), refit]:
        require(model["profile_certified"] and model["rank"] == model["potential_rank"])
    s = tw["sparse"]
    families = s["families"]
    hits = sum(len(families[i]["equations"]) for i in tw["retained"])
    y, e = map(Q, post["input"]["reading"])
    gap = min(max(y - e - Q(b), Q(a) - y - e) for a, b in s["uniform"])
    require(40 < gap < 41 and hits == 93)
    synthetic = results["charged"]["results"]["additive"]
    require(synthetic["sparse"]["families"][0]["faces"][0]["sample"] == ["1"])
    return {
        "source_sha256": FILES | {campaign.ID: campaign.SHA, ID: SHA},
        "crosscheck": crosscheck(post),
        "groups": len(families),
        "retained_supports": hits,
        "uniform_groups": [i for i, f in enumerate(families) if f["uniform"]],
        "uniform_gap_hz": str(gap),
        "extra_percentage_points": str(100 * (four - five)),
    }


def generate(folder, lean):
    for k, v in inputs().items():
        require(tomllib.loads((ROOT / f"examples/revise/{k}.toml").read_text()) == v)
    for k in ("joint", "open"):
        require(
            tomllib.loads((ROOT / f"examples/campaign/{k}.toml").read_text())
            == campaign.inputs()[k]
        )
    flow = workflow.run(ROOT / "examples/workflow/revise.toml")
    lab.write_file(folder / "revise.json", lab.encode(flow))
    results = flow["results"]
    for k, result in results.items():
        if k not in ("joint", "opened"):
            lab.write_file(folder / (k + ".json"), lab.encode(result))
    lab.write_file(folder / "controls.json", lab.encode(controls(results)))
    for name in LEAN:
        src = revise_lean.certificate(results[name])
        lab.write_file(folder / (name + ".lean"), src)
        if lean:
            print(name, verify(src, theorem=THEOREM, also=revise_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("folder", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    generate(args.folder, args.verify)
