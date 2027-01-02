"""Experiments separating wave profiles by internal measurements."""

import tomllib

from .budget_inputs import ROOT
from .inputs_toml import write

EX = ROOT / "examples/rosen"
OUT = ROOT / "reports/rosen"
FLOW = ROOT / "examples/workflow/rosen.toml"


def cases():
    return {
        "demo": (
            {
                "mode": "slab",
                "degree": 2,
                "amplitude": "1/4",
                "orders": [1, 2, 3],
                "precision": "1/100000000",
                "error": "3/20",
            },
            "aliased",
        ),
        "edge": ({"mode": "slab", "degree": 1, "amplitude": "1/2", "orders": [1, 2]}, "aliased"),
        "one": ({"mode": "slab", "degree": 1, "amplitude": 1}, "unique"),
        "many": ({"mode": "slab", "degree": 2, "amplitude": "1/6"}, "aliased"),
        "cross": ({"mode": "sensor", "curves": [[0, 1], [0], [1]], "error": "1/5"}, "separated"),
        "duplicate": ({"mode": "sensor", "curves": [[1, 1], [1, 1], [0]]}, "overlap"),
        "stopped": (
            {"mode": "sensor", "curves": [[0], [0, 1, -1]], "budget": 0, "error": "1/6"},
            "unresolved",
        ),
    }


def updates():
    return {
        "empty": ("one", {"amplitude": "11/10"}, "empty"),
        "noisy": ("demo", {"precision": "1/10000", "error": "19/125"}, "aliased"),
        "touch": ("cross", {"error": "1/4"}, "overlap"),
        "restricted": ("cross", {"range": [0, "1/4"]}, "overlap"),
        "finished": ("stopped", {"budget": 8}, "overlap"),
    }


def inputs():
    return {k: a for k, (a, _) in cases().items()} | {k: t for k, (_, t, _) in updates().items()}


def recipe():
    steps = []
    for name, (_, status) in cases().items():
        steps.append(
            f'[[steps]]\nname = "{name}"\nrun = "rosen"\nfile = "../rosen/{name}.toml"\n[steps.expect]\nstatus = "{status}"\n'
        )
    for name, (base, _, status) in updates().items():
        steps.append(
            f'[[steps]]\nname = "{name}"\nobserve = "{base}"\nfile = "../rosen/{name}.toml"\n[steps.expect]\nstatus = "{status}"\n'
        )
    return "\n".join(steps)


def load(key):
    return tomllib.loads((EX / f"{key}.toml").read_text())


if __name__ == "__main__":
    write(EX, inputs())
    FLOW.write_text(recipe())
