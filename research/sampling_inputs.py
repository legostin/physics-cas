"""Representative budgets, strict endpoint examples and refinements."""

import tomllib
from pathlib import Path

from .inputs_toml import write

ROOT = Path(__file__).resolve().parents[1]
EX = ROOT / "examples/sampling"
OUT = ROOT / "reports/sampling"
FLOW = ROOT / "examples/workflow/sampling.toml"

# A blank parent starts a fresh problem. Observations refine the same degree.
CASES = {
    "quartic": (None, {"degree": 4, "error": "0.30"}, "optimal"),
    "near": ("quartic", {"error": "0.38", "budget": 140}, "gap"),
    "short": ("near", {"budget": 136}, "insufficient"),
    "enough": ("near", {"budget": 147}, "sufficient"),
    "closer": ("near", {"error": "0.382", "budget": 543}, "sufficient"),
    "large": ("quartic", {"error": "0.38268"}, "bounded"),
    "edge": ("quartic", {"angle": "1/8"}, "impossible"),
    "beyond": ("quartic", {"error": "0.39"}, "impossible"),
    "exact": (None, {"degree": 8, "error": 0}, "optimal"),
    "half": (None, {"degree": 3, "error": "1/2"}, "impossible"),
    "closed": (None, {"degree": 2, "error": "1/2"}, "bounded"),
}


def load(name):
    return tomllib.loads((EX / (name + ".toml")).read_text())


def recipe():
    steps = []
    for name, (parent, _, status) in CASES.items():
        kind = 'run = "sampling"' if parent is None else f'observe = "{parent}"'
        steps.append(
            f'[[steps]]\nname = "{name}"\n{kind}\nfile = "../sampling/{name}.toml"\n'
            f'[steps.expect]\nstatus = "{status}"\n'
        )
    return "\n".join(steps)


if __name__ == "__main__":
    write(EX, {k: row[1] for k, row in CASES.items()})
    FLOW.write_text(recipe())
