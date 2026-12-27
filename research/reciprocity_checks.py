"""Replay 074, including synthetic holdouts, certificates and independent controls."""

import argparse
import tomllib
from pathlib import Path

from physics_cas import lab, reciprocity_lean, workflow
from physics_cas.lean import verify
from physics_cas.reciprocity_rows import check
from physics_cas.synthesis_lean import THEOREM

from .reciprocity_controls import controls
from .reciprocity_figure import figure
from .reciprocity_inputs import FLOW, ROOT, inputs

PROOFS = ("toy", "survey", "null", "changed", "electron", "third")


def generate(folder, lean):
    for k, v in inputs().items():
        check(tomllib.loads((ROOT / f"examples/reciprocity/{k}.toml").read_text()) == v)
    flow = workflow.run(FLOW)
    lab.write_file(folder / "reciprocity.json", lab.encode(flow))
    results = flow["results"]
    check(results["survey"]["input"] == inputs()["survey"])
    for k, v in results.items():
        if k != "models":
            lab.write_file(folder / f"{k}.json", lab.encode(v))
    extra = controls(results)
    lab.write_file(folder / "controls.json", lab.encode(extra))
    lab.write_file(folder / "sources.svg", figure(results, extra))
    for key in PROOFS:
        src = reciprocity_lean.certificate(results[key])
        lab.write_file(folder / f"{key}.lean", src)
        if lean:
            print(key, verify(src, theorem=THEOREM, also=reciprocity_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("folder", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    generate(args.folder, args.verify)
