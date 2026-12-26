"""Reproducible scans of geometric actions, including independent physical controls."""

import argparse
import tomllib
from fractions import Fraction as Q
from pathlib import Path

from physics_cas import lab, origin_lean, workflow
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM, _real

from .coherence_inputs import ROOT
from .origin_controls import controls
from .origin_figure import figure
from .origin_inputs import inputs

FLOW = ROOT / "examples/workflow/origin.toml"
LEAN = ("toySignal", "linked", "bare", "checked", "recover", "refute", "envelope")


def table_proof(data):
    proof = origin_lean.Proof()
    for key, (u, a, b) in data.items():
        q = f"({_real(Q(u))}+t*{_real(Q(b))})"
        if key == "earth":
            condition = f"0.91 ≤ |1 - {q}|"
            steps = "apply le_trans _ (le_abs_self _)\n  linarith"
            bound = "0.002"
        elif key == "diff":
            condition = f"0.0027 ≤ |{q}|"
            steps = "apply le_trans _ (neg_le_abs _)\n  linarith"
            bound = "0.002"
        else:
            condition = f"|1 - {q}| ≤ 1"
            steps = "rw [abs_le]\n  constructor <;> linarith"
            bound = "0.004"
        proof.claim(f"∀ t : ℝ, -0.1 ≤ t → t ≤ 0.1 → {condition}", "intro t lo hi\n  " + steps)
        proof.number(f"|{_real(Q(a))}| ≤ {bound}")
    return (
        "-- Charge envelope over a common ten percent change in the nuclear Coulomb term.\n"
        "-- The nuclear table itself is an external input.\n"
        "import PhysicsCAS.Origin\n"
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {name}\n" for name in origin_lean.LEMMAS)
    )


def generate(folder, lean):
    for k, v in inputs().items():
        if tomllib.loads((ROOT / f"examples/origin/{k}.toml").read_text()) != v:
            raise ArithmeticError(k)
    flow = workflow.run(FLOW)
    lab.write_file(folder / "origin.json", lab.encode(flow))
    results = flow["results"]
    for k, r in results.items():
        if r["format"] == "physics-cas/origin/1":
            lab.write_file(folder / f"{k}.json", lab.encode(r))
    checked = controls(results)
    lab.write_file(folder / "controls.json", lab.encode(checked))
    lab.write_file(folder / "search.svg", figure(results, checked))
    for k in LEAN:
        src = (
            table_proof(checked["envelope"])
            if k == "envelope"
            else origin_lean.certificate(results[k])
        )
        lab.write_file(folder / f"{k}.lean", src)
        if lean:
            print(k, verify(src, theorem=THEOREM, also=origin_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("folder", type=Path)
    parser.add_argument("--verify", action="store_true")
    args = parser.parse_args()
    generate(args.folder, args.verify)
