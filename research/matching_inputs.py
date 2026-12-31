"""Continuous double targets and neighbouring admissible integer sectors."""

import tomllib

from .budget_inputs import ROOT
from .inputs_toml import write

EX = ROOT / "examples/matching"
OUT = ROOT / "reports/matching"
FLOW = ROOT / "examples/workflow/matching.toml"


def cases():
    return {
        "demo": ({"mode": "continuous", "energy": 0, "ppm": 0, "band": True}, "multiple"),
        "tile": ({"mode": "lattice", "energy": 0, "x": 43}, "bracketed"),
    }


def updates():
    return {
        "exact": ("demo", {"band": False}, "multiple"),
        "positive": ("demo", {"energy": 1}, "multiple"),
        "more": ("demo", {"ppm": 90000}, "multiple"),
        "less": ("demo", {"ppm": -30000}, "no_witness"),
        "mirror": ("tile", {"x": -43}, "bracketed"),
        "far": ("tile", {"x": 85}, "bracketed"),
        "back": ("tile", {"x": -85}, "bracketed"),
        "drift": ("tile", {"x": -81}, "bracketed"),
        "previous": ("tile", {"x": -101}, "bracketed"),
    }


def inputs():
    return {k: a for k, (a, _) in cases().items()} | {k: t for k, (_, t, _) in updates().items()}


def recipe():
    steps = []
    for name, (_, status) in cases().items():
        steps.append(
            f'[[steps]]\nname = "{name}"\nrun = "matching"\nfile = "../matching/{name}.toml"\n[steps.expect]\nstatus = "{status}"\n'
        )
    for name, (base, _, status) in updates().items():
        steps.append(
            f'[[steps]]\nname = "{name}"\nobserve = "{base}"\nfile = "../matching/{name}.toml"\n[steps.expect]\nstatus = "{status}"\n'
        )
    return "\n".join(steps)


def load(key):
    return tomllib.loads((EX / f"{key}.toml").read_text())


if __name__ == "__main__":
    write(EX, inputs())
    FLOW.write_text(recipe())
