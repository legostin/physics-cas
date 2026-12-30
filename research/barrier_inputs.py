"""Reproduction and two-term stress tests of the twist-four mean potential."""

import tomllib

from .budget_inputs import ROOT
from .inputs_toml import write

EX = ROOT / "examples/barrier"
OUT = ROOT / "reports/barrier"
FLOW = ROOT / "examples/workflow/barrier.toml"


def cases():
    return {
        "unit": ({"mode": "local", "bulk": 1, "wall": 1, "order": 48, "nodes": 3}, "pair"),
        "demo": ({"mode": "fold", "share": "1/2", "order": 48, "samples": 12}, "fold"),
        "curve": ({"mode": "map", "order": 48, "divisions": 20, "samples": 8}, "sampled"),
        "fixed": ({"mode": "profile", "order": 48, "share": "1/2"}, "profile"),
    }


def updates():
    return {
        "reverse": ("unit", {"wall": -1}, "pair"),
        "bulk": ("unit", {"wall": 0}, "pair"),
        "boundary": ("unit", {"bulk": 0}, "pair"),
        "percent": ("unit", {"bulk": str(10**29), "wall": 250, "nodes": 5}, "pair"),
        "joint": ("unit", {"order": 80, "nodes": 5}, "pair"),
        "left": ("demo", {"share": 0}, "fold"),
        "right": ("demo", {"share": 1}, "fold"),
        "refined": ("demo", {"order": 80, "samples": 24}, "fold"),
        "test": ("demo", {"share": "0.51373848", "order": 64, "samples": 16}, "fold"),
    }


def inputs():
    return {k: a for k, (a, _) in cases().items()} | {k: t for k, (_, t, _) in updates().items()}


def recipe():
    steps = []
    for name, (_, status) in cases().items():
        steps.append(
            f'[[steps]]\nname = "{name}"\nrun = "barrier"\nfile = "../barrier/{name}.toml"\n[steps.expect]\nstatus = "{status}"\n'
        )
    for name, (base, _, status) in updates().items():
        steps.append(
            f'[[steps]]\nname = "{name}"\nobserve = "{base}"\nfile = "../barrier/{name}.toml"\n[steps.expect]\nstatus = "{status}"\n'
        )
    return "\n".join(steps)


def load(key):
    return tomllib.loads((EX / f"{key}.toml").read_text())


if __name__ == "__main__":
    write(EX, inputs())
    FLOW.write_text(recipe())
