"""Exact endpoints, interval readings and a pair with matching extra traces."""

import tomllib
from pathlib import Path

from .inputs_toml import write

ROOT = Path(__file__).resolve().parents[1]
EX = ROOT / "examples/gain"
FLOW = ROOT / "examples/workflow/gain.toml"
OUT = ROOT / "reports/gain"


def summary(p, x, y):
    return {"mode": "summary", "power": p, "real": x, "imag": y}


CASES = {
    "complete": (
        None,
        {
            "mode": "tensor",
            "electric": [[3, 0, 0], [0, -2, 0], [0, 0, -1]],
            "magnetic": [[0, 2, 0], [2, 0, 0], [0, 0, 0]],
        },
        "single",
    ),
    "wave": (
        None,
        {
            "mode": "tensor",
            "electric": [[2, 0, 0], [0, 1, 0], [0, 0, -3]],
            "magnetic": [[0, 0, 0], [0, 0, 2], [0, 2, 0]],
        },
        "excluded",
    ),
    "forget_one": ("complete", {"mode": "summary"}, "ambiguous"),
    "forget_two": ("wave", {"mode": "summary"}, "ambiguous"),
    "levels": (None, summary(12, 8, 0), "ambiguous"),
    "exact": ("levels", {"absolute_sq": 4}, "always_compatible"),
    "close": ("exact", {"absolute_sq": "3.99999999999999999999999999999"}, "ambiguous"),
    "intervals": (None, summary([10, 12], [-5, -3], [4, 7]) | {"error": "1/2"}, "ambiguous"),
    "touch": ("intervals", {"error_sq": "19/48"}, "always_compatible"),
    "mixed": ("intervals", {"absolute_sq": "7/4"}, "always_compatible"),
    "near": (
        None,
        summary(2, 1, -1) | {"absolute_sq": "0.64644660940672623779", "bits": 3},
        "ambiguous",
    ),
    "far": ("near", {"absolute_sq": "0.64644660940672623780"}, "always_compatible"),
    "conflict": ("near", {"power": [0, 1]}, "inconsistent"),
    "zero": (None, summary(0, 0, 0), "always_compatible"),
    "circular": (
        None,
        summary([0, 10], [-2, 3], [-3, 4]) | {"error_sq": "1/2"},
        "always_compatible",
    ),
    "real": (None, summary(7, 7, 0) | {"error": "1/2"}, "always_compatible"),
}


def load(name):
    return tomllib.loads((EX / (name + ".toml")).read_text())


def recipe():
    steps = []
    for name, (prev, _, status) in CASES.items():
        op = f'observe = "{prev}"' if prev else 'run = "copies"'
        steps.append(
            f'[[steps]]\nname = "{name}"\n{op}\nfile = "../gain/{name}.toml"\n'
            f'[steps.expect]\nstatus = "{status}"\n'
        )
    return "\n".join(steps)


if __name__ == "__main__":
    write(EX, {n: r[1] for n, r in CASES.items()})
    FLOW.write_text(recipe())
