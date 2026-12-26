"""Replay the released-source workflow and check its compiled Lean certificates."""

import argparse
import tomllib
from pathlib import Path

from physics_cas import lab, orbit_lean, workflow
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .coherence_inputs import ROOT
from .sourcefit_inputs import inputs

LEAN = (
    "separated",
    "zero",
    "published",
    "ideal",
    "revealed",
    "chosen",
    "plan",
    "separate",
    "mixed",
)
FLOW = ROOT / "examples/workflow/sourcefit.toml"


def lemmas(report):
    names = orbit_lean.LEMMAS + orbit_lean.RELEASE_LEMMAS
    return names + (orbit_lean.BAND_LEMMAS if "intervals" in report else ())


def generate(folder, lean):
    for name, spec in inputs().items():
        if tomllib.loads((ROOT / f"examples/sourcefit/{name}.toml").read_text()) != spec:
            raise ArithmeticError(name)
    flow = workflow.run(FLOW)
    lab.write_file(folder / "sourcefit.json", lab.encode(flow))
    results = flow["results"]
    for name, r in results.items():
        if name != "pair":
            lab.write_file(folder / (name + ".json"), lab.encode(r))
    for name in LEAN:
        src = orbit_lean.certificate(results[name])
        lab.write_file(folder / (name + ".lean"), src)
        if lean:
            axioms = verify(src, theorem=THEOREM, also=lemmas(results[name]))
            print(name, axioms, flush=True)
    from .sourcefit_controls import controls

    lab.write_file(folder / "controls.json", lab.encode(controls(results)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("folder", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    generate(args.folder, args.verify)
