"""Reproduce study 061, test the precision window and verify its certificates."""

import argparse
import tomllib
from fractions import Fraction as Q
from itertools import pairwise
from pathlib import Path

from physics_cas import campaign, campaign_lean, lab, workflow
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .campaign_corners import check_polygons
from .campaign_inputs import BETA, ERR, ID, SHA, TARGETS, inputs, readings, ytterbium
from .latent_corners import require
from .latent_inputs import FILES

ROOT = Path(__file__).resolve().parents[1]
LEAN = ("triangle", "conflict", "joint", "opened")


def stress(results):
    def run(s, with_sum=True):
        return campaign.study(ytterbium(s, closure=with_sum))

    ratio = abs(Q(BETA[1]) + Q(BETA[2]) - Q(BETA[4])) * 100 / (ERR[1] + ERR[2] + ERR[4])
    require(ratio == Q(55, 47))
    lo = results["joint"]
    hi = results["wide"]
    require(results["conflict"]["status"] == "inconsistent")
    require(results["opened"]["status"] == "rejected")
    require([p["worst"] for p in lo["plans"]] == [2, 2, 1])

    # Use a shared readout as an actual input. Keeping each alternative feasible
    # separately is insufficient if their histories cannot be reconciled.
    def reopen(report, plan):
        test = plan["tests"][0]
        case = test["cases"][test["witness"]]
        new = campaign.observe(report, {"readings": case["common"]})
        require(new["active"] == report["active"])
        return case["common"]

    witnesses = [reopen(lo, p) for p in lo["plans"][:2]]
    witnesses.append(reopen(hi, hi["plans"][-1]))
    first = {k: campaign.observe(lo, readings([k]))["status"] for k in TARGETS}
    require(set(first.values()) == {"rejected"})
    bounds = {
        str(ratio): run(str(ratio)),
        "1.2": lo,
        "1.25": run("1.25"),
        "1.2715": run("1.2715"),
        "1.2716": run("1.2716"),
        "1.28": hi,
        "1.30": run("1.30"),
    }
    window = {s: t["plan"]["critical"] for s, t in bounds.items()}
    require(all(t["active"] == [1, 2] for t in bounds.values()))
    require(all(Q(a) > Q(b) for a, b in pairwise(window.values())))
    require(Q(window["1.2715"]) > 1 > Q(window["1.2716"]))
    no_sum = {
        "1": results["adjacent"],
        "1.05": run("1.05", False),
        "1.06": run("1.06", False),
        "1.2": run("1.2", False),
    }
    require(no_sum["1.05"]["status"] == "separable" and no_sum["1.06"]["status"] == "ambiguous")
    require(0 in no_sum["1.2"]["active"])
    theory = {t: campaign.study(ytterbium(theory=t))["plan"]["critical"] for t in ("0.005", "0.01")}
    require(Q(theory["0.005"]) > 1 and Q(theory["0.01"]) == 0)
    return {
        "source_sha256": {k: v for k, v in FILES.items() if k != "2601.08487v2"} | {ID: SHA},
        "closure_minimum": str(ratio),
        "with_closure": window,
        "without_closure": {s: r["plan"]["critical"] for s, r in no_sum.items()},
        "theory": theory,
        "published_alone": first,
        "common_readouts": witnesses,
        "polygon": check_polygons(lo),
    }


def generate(folder, lean):
    for k, v in inputs().items():
        path = ROOT / f"examples/campaign/{k}.toml"
        require(tomllib.loads(path.read_text()) == v)
    flow = workflow.run(ROOT / "examples/workflow/campaign.toml")
    lab.write_file(folder / "campaign.json", lab.encode(flow))
    results = flow["results"]
    for k, result in results.items():
        if k != "laws":
            lab.write_file(folder / (k + ".json"), lab.encode(result))
    for name in LEAN:
        src = campaign_lean.certificate(results[name])
        lab.write_file(folder / (name + ".lean"), src)
        if lean:
            print(name, verify(src, theorem=THEOREM, also=campaign_lean.LEMMAS), flush=True)
    lab.write_file(folder / "controls.json", lab.encode(stress(results)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("folder", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    generate(args.folder, args.verify)
