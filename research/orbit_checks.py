"""Generate the shared-action study and verify the selected compiled certificates."""

import argparse
import tomllib
from pathlib import Path

from physics_cas import lab, orbit_lean, workflow
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .coherence_inputs import ROOT
from .orbit_inputs import inputs

LEAN = ("toy", "chain", "spin", "materials", "choices", "altered", "control", "precise", "rejected")
NAMES = (
    "toy",
    "resolved",
    "chain",
    "spin",
    "materials",
    "linked",
    "choices",
    "remote",
    "altered",
    "normal",
    "control",
    "third",
    "before",
    "precise",
    "after",
    "retained",
    "rejected",
)


def generate(folder, lean):
    for name, item in inputs().items():
        if tomllib.loads((ROOT / f"examples/orbit/{name}.toml").read_text()) != item:
            raise ArithmeticError(name)
    flow = workflow.run(ROOT / "examples/workflow/orbit.toml")
    lab.write_file(folder / "orbit.json", lab.encode(flow))
    results = flow["results"]
    for name in NAMES:
        lab.write_file(folder / (name + ".json"), lab.encode(results[name]))
    for name in LEAN:
        src = orbit_lean.certificate(results[name])
        lab.write_file(folder / (name + ".lean"), src)
        if lean:
            print(name, verify(src, theorem=THEOREM, also=orbit_lean.LEMMAS), flush=True)
    from .orbit_controls import controls

    lab.write_file(folder / "controls.json", lab.encode(controls(results)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("folder", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    generate(args.folder, args.verify)
