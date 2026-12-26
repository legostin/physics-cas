"""Generate, verify and record the state-energy workflow and its controls."""

import argparse
import tomllib
from pathlib import Path

from physics_cas import lab, levels_lean, workflow
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .coherence_inputs import ROOT
from .levels_controls import controls
from .levels_inputs import inputs

FLOW = ROOT / "examples/workflow/levels.toml"
LEAN = ("example", "conflict", "rubidium", "combined", "equality", "fake")


def generate(folder, lean):
    for k, v in inputs().items():
        if tomllib.loads((ROOT / f"examples/levels/{k}.toml").read_text()) != v:
            raise ArithmeticError(k)
    flow = workflow.run(FLOW)
    lab.write_file(folder / "levels.json", lab.encode(flow))
    results = flow["results"]
    for k, r in results.items():
        lab.write_file(folder / f"{k}.json", lab.encode(r))
    lab.write_file(folder / "controls.json", lab.encode(controls(results)))
    for k in LEAN:
        src = levels_lean.certificate(results[k])
        lab.write_file(folder / f"{k}.lean", src)
        if lean:
            print(k, verify(src, theorem=THEOREM, also=levels_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("folder", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    generate(args.folder, args.verify)
