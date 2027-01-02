"""Start with the polynomial map. Test exact aliases, then change the noise model."""

import tomllib
from pathlib import Path

from .inputs_toml import write

ROOT = Path(__file__).resolve().parents[1]
EX = ROOT / "examples/copies"
OUT = ROOT / "reports/copies"
FLOW = ROOT / "examples/workflow/copies.toml"


def measured(e, h=None):
    data = {"mode": "tensor", "electric": e}
    if h is not None:
        data["magnetic"] = h
    return "laws", data


CROSS = [[0, 0, 0], [0, 0, 1], [0, 1, 0]]
CASES = {
    "laws": (None, {"mode": "discover"}, "equivalent"),
    "axial": (*measured([[2, 0, 0], [0, -1, 0], [0, 0, -1]]), "single"),
    "blind": (*measured([[2, 0, 0], [0, 0, 0], [0, 0, -2]], CROSS), "excluded"),
    "null": (*measured([[0, 0, 0], [0, 1, 0], [0, 0, -1]], CROSS), "single"),
    "triple": (
        *measured([[0, 1, 0], [1, 0, 0], [0, 0, 0]], [[0, 0, 1], [0, 0, 0], [1, 0, 0]]),
        "excluded",
    ),
    "general": (*measured([[1, 1, 0], [1, 2, 0], [0, 0, -3]]), "excluded"),
    "complex": (
        *measured(
            [[-7, -3, 24], [-3, -22, -6], [24, -6, 29]],
            [["-7/2", 6, 12], [6, -11, 12], [12, 12, "29/2"]],
        ),
        "single",
    ),
    "coarse": ("laws", {"mode": "wave", "d": 1, "n": 1, "error": "1/2", "bits": 5}, "undecided"),
    "resolved": ("coarse", {"bits": 48}, "excluded"),
    "weak": ("resolved", {"boost": "1/2"}, "compatible"),
    "strong": ("resolved", {"boost": 2}, "compatible"),
    "contact": (
        "laws",
        {"mode": "wave", "d": 1, "n": "10/3", "absolute_sq": "17/18", "bits": 4},
        "compatible",
    ),
    "just_below": ("contact", {"absolute_sq": "0.9444444444444444", "bits": 64}, "excluded"),
    "phases": ("laws", {"mode": "wave", "d": [1, -1], "n": [2, "3/5"]}, "bounded"),
    "field": (None, {"mode": "field", "error": "0.30"}, "positive_floor"),
    "full": ("field", {"error": 1}, "zero_floor"),
}


def load(name):
    return tomllib.loads((EX / (name + ".toml")).read_text())


def recipe():
    steps = []
    for name, (parent, _, status) in CASES.items():
        kind = 'run = "copies"' if parent is None else f'observe = "{parent}"'
        steps.append(
            f'[[steps]]\nname = "{name}"\n{kind}\nfile = "../copies/{name}.toml"\n'
            f'[steps.expect]\nstatus = "{status}"\n'
        )
    return "\n".join(steps)


if __name__ == "__main__":
    write(EX, {name: v[1] for name, v in CASES.items()})
    FLOW.write_text(recipe())
