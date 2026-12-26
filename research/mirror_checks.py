"""Reproduce the second-order programme and its certificates."""

import argparse
import tomllib
from pathlib import Path

from physics_cas import lab, mirror_lean, workflow
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .coherence_inputs import ROOT
from .mirror_controls import controls, sharp
from .mirror_figure import figure
from .mirror_inputs import inputs
from .mirror_proofs import counterexamples, design_proof

FLOW = ROOT / "examples/workflow/mirror.toml"
LEAN = ("toy", "survey", "sharp", "tuned", "zeros", "design", "both")


def proof(key, results, extra):
    if key == "sharp":
        return sharp(results["survey"])
    if key == "zeros":
        return counterexamples(extra["first_at_fixed_matching"])
    if key == "design":
        return design_proof()
    return mirror_lean.certificate(results[key])


def generate(folder, lean):
    for k, v in inputs().items():
        if tomllib.loads((ROOT / f"examples/mirror/{k}.toml").read_text()) != v:
            raise ArithmeticError(k)
    flow = workflow.run(FLOW)
    lab.write_file(folder / "mirror.json", lab.encode(flow))
    results = flow["results"]
    for name, value in results.items():
        lab.write_file(folder / f"{name}.json", lab.encode(value))
    extra = controls(results)
    lab.write_file(folder / "controls.json", lab.encode(extra))
    lab.write_file(folder / "pairs.svg", figure(results, extra))
    for key in LEAN:
        src = proof(key, results, extra)
        lab.write_file(folder / f"{key}.lean", src)
        if lean:
            print(key, verify(src, theorem=THEOREM, also=mirror_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("folder", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    generate(args.folder, args.verify)
