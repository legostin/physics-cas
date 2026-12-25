"""Generate the noisy measurement study and verify the selected compiled certificates."""

import argparse
import tomllib
from pathlib import Path

from physics_cas import lab, orbit_lean, workflow
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .coherence_inputs import ROOT
from .remeasure_inputs import inputs

LEAN = ("toy", "missing", "blind", "impossible", "published", "plan", "chosen", "rejected")
NAMES = (
    "toy",
    "missing",
    "blind",
    "impossible",
    "published",
    "normal",
    "six",
    "coarse",
    "survey",
    "plan",
    "chosen",
    "lab",
    "all",
    "retained",
    "rejected",
)


def generate(folder, lean):
    for name, item in inputs().items():
        if tomllib.loads((ROOT / f"examples/remeasure/{name}.toml").read_text()) != item:
            raise ArithmeticError(name)
    flow = workflow.run(ROOT / "examples/workflow/remeasure.toml")
    lab.write_file(folder / "remeasure.json", lab.encode(flow))
    results = flow["results"]
    for name in NAMES:
        lab.write_file(folder / (name + ".json"), lab.encode(results[name]))
    for name in LEAN:
        src = orbit_lean.certificate(results[name])
        lab.write_file(folder / (name + ".lean"), src)
        if lean:
            print(
                name,
                verify(src, theorem=THEOREM, also=orbit_lean.LEMMAS + orbit_lean.BAND_LEMMAS),
                flush=True,
            )
    from .remeasure_controls import controls

    lab.write_file(folder / "controls.json", lab.encode(controls(results)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("folder", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    generate(args.folder, args.verify)
