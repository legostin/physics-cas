"""Input recipes for two exact classes and the local flux spacing."""

import tomllib

from .budget_inputs import ROOT
from .inputs_toml import write

EX = ROOT / "examples/flux"
OUT = ROOT / "reports/flux"
FLOW = ROOT / "examples/workflow/flux.toml"


def cases():
    return {
        "demo": ({"mode": "window", "low": 79854, "high": 79862}, "isolated"),
        "control": ({"mode": "sign", "effective": 79858}, "control"),
        "origin": ({"mode": "project", "raw": [4, 4, -4, -4, 79968]}, "lifted"),
        "middle": ({"mode": "lift", "flux": [-1, 1, 79858], "fiber": [0, 0]}, "lifted"),
    }


def updates():
    return {
        "near": ("demo", {"low": 79966, "high": 79974}, "isolated"),
        "runaway": ("demo", {"low": 79859, "high": 79861}, "empty"),
        "other": ("control", {"effective": 79966}, "control"),
        "before": ("origin", {"raw": [0, 0, 0, 0, 4]}, "lifted"),
        "odd": ("origin", {"raw": [4, -16, -4, 20, 79968]}, "outside"),
        "shift": ("middle", {"fiber": [7, -3]}, "lifted"),
        "wrong": ("middle", {"flux": [1, 1, 79858]}, "outside"),
        "different": ("middle", {"flux": [0, 1, 79858]}, "outside"),
    }


def inputs():
    return {k: a for k, (a, _) in cases().items()} | {k: t for k, (_, t, _) in updates().items()}


def recipe():
    steps = []
    for name, (_, status) in cases().items():
        steps.append(
            f'[[steps]]\nname = "{name}"\nrun = "flux"\nfile = "../flux/{name}.toml"\n[steps.expect]\nstatus = "{status}"\n'
        )
    for name, (base, _, status) in updates().items():
        steps.append(
            f'[[steps]]\nname = "{name}"\nobserve = "{base}"\nfile = "../flux/{name}.toml"\n[steps.expect]\nstatus = "{status}"\n'
        )
    return "\n".join(steps)


def load(key):
    return tomllib.loads((EX / f"{key}.toml").read_text())


if __name__ == "__main__":
    write(EX, inputs())
    FLOW.write_text(recipe())
