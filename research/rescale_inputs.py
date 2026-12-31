"""Reproduce the optimal weights, finite trial and controls."""

import tomllib

from .budget_inputs import ROOT
from .inputs_toml import write

EX = ROOT / "examples/rescale"
OUT = ROOT / "reports/rescale"
FLOW = ROOT / "examples/workflow/rescale.toml"


def oscillator(kepler, spring):
    return [
        ["unit", 0, 1, 1, 0, 0],
        ["kepler", kepler, 0, -3, 2, 0],
        ["spring", spring, 0, 0, 2, 0],
    ]


def cases():
    return {
        "demo": ({"mode": "model", "strategy": "reference", "anchor": "m"}, "broken"),
        "jump": (
            {
                "mode": "trial",
                "start": [5, 1, 79830],
                "factor": 5,
                "seed": [1681871, 8276, 185, 123, 1243, 93, 196],
            },
            "negative",
        ),
        "tie": (
            {
                "mode": "fit",
                "axes": ["radius", "time", "mass"],
                "equations": oscillator(1, 1),
                "readings": [["velocity", 1, -1, 0], ["angular", 2, -1, 1]],
            },
            "broken",
        ),
    }


def updates():
    return {
        "flat": ("demo", {"strategy": "flat"}, "broken"),
        "strict": ("demo", {"strategy": "strict"}, "impossible"),
        "leading": ("demo", {"strategy": "leading"}, "exact"),
        "first": ("demo", {"anchor": "n"}, "broken"),
        "reverse": ("demo", {"anchor": "G"}, "broken"),
        "control": ("jump", {"start": [5, 1, 79910]}, "positive"),
        "forces": ("tie", {"equations": oscillator(0, 1)}, "broken"),
        "subset": ("tie", {"equations": oscillator(0, 0)[:2]}, "exact"),
        "single": ("subset", {"equations": oscillator(0, 0)[:1]}, "exact"),
    }


def inputs():
    return {k: a for k, (a, _) in cases().items()} | {k: t for k, (_, t, _) in updates().items()}


def recipe():
    steps = []
    for name, (_, status) in cases().items():
        steps.append(
            f'[[steps]]\nname = "{name}"\nrun = "rescale"\nfile = "../rescale/{name}.toml"\n[steps.expect]\nstatus = "{status}"\n'
        )
    for name, (base, _, status) in updates().items():
        steps.append(
            f'[[steps]]\nname = "{name}"\nobserve = "{base}"\nfile = "../rescale/{name}.toml"\n[steps.expect]\nstatus = "{status}"\n'
        )
    return "\n".join(steps)


def load(key):
    return tomllib.loads((EX / f"{key}.toml").read_text())


if __name__ == "__main__":
    write(EX, inputs())
    FLOW.write_text(recipe())
