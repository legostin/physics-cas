"""Offline reproduction of study 071 from derived clock inequalities."""

import argparse
import tomllib
from pathlib import Path

from physics_cas import lab, tone_lean, workflow
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM
from physics_cas.tone_circle import check

from .tone_controls import controls
from .tone_figure import figure
from .tone_inputs import ROOT, archived
from .tone_proofs import loss_theorem

FLOW = ROOT / "examples/workflow/tone.toml"
LEAN = (
    "toy",
    "line100",
    "line200",
    "line400",
    "line800",
    "line1600",
    "wide",
    "loss",
    "reserve",
    "rest",
)


def generate(folder, lean):
    for k, v in archived().items():
        check(tomllib.loads((ROOT / f"examples/tone/{k}.toml").read_text()) == v)
    flow = workflow.run(FLOW)
    lab.write_file(folder / "tone.json", lab.encode(flow))
    results = flow["results"]
    for name, value in results.items():
        if name != "models":
            lab.write_file(folder / f"{name}.json", lab.encode(value))
    for name in (*LEAN, "robust"):
        src = loss_theorem(results) if name == "robust" else tone_lean.certificate(results[name])
        lab.write_file(folder / f"{name}.lean", src)
        if lean:
            print(name, verify(src, theorem=THEOREM, also=tone_lean.LEMMAS), flush=True)
    extra = controls(results)
    lab.write_file(folder / "controls.json", lab.encode(extra))
    lab.write_file(folder / "limits.svg", figure(results, extra))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("folder", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    generate(args.folder, args.verify)
