"""Reproduce the public aggregate experiment and certify both frequency bands."""

import argparse
import tomllib
from pathlib import Path

from physics_cas import lab, sweep_lean, workflow
from physics_cas.dual_scale import check
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .sweep_controls import compare_proof, controls, source
from .sweep_figure import figure
from .sweep_inputs import ROOT, archived

FLOW = ROOT / "examples/workflow/sweep.toml"


def generate(folder, lean):
    for k, v in archived().items():
        check(tomllib.loads((ROOT / f"examples/sweep/{k}.toml").read_text()) == v)
    flow = workflow.run(FLOW)
    lab.write_file(folder / "sweep.json", lab.encode(flow))
    results = flow["results"]
    meta = source()
    for k, r in results.items():
        lab.write_file(folder / f"{k}.json", lab.encode(r))
    for key in (*results, "fixed"):
        src = (
            compare_proof(results, meta) if key == "fixed" else sweep_lean.certificate(results[key])
        )
        lab.write_file(folder / f"{key}.lean", src)
        if lean:
            print(key, verify(src, theorem=THEOREM, also=sweep_lean.LEMMAS), flush=True)
    extra = controls(results, meta)
    lab.write_file(folder / "controls.json", lab.encode(extra))
    lab.write_file(folder / "predictions.svg", figure(extra, meta))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("folder", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    generate(args.folder, args.verify)
