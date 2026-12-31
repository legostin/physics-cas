"""Automatic ratio bounds with two strict polynomial constraints."""

import tomllib

from .budget_inputs import ROOT
from .inputs_toml import write

EX = ROOT / "examples/ratio"
OUT = ROOT / "reports/ratio"
FLOW = ROOT / "examples/workflow/ratio.toml"


def cases():
    return {
        "demo": ({"mode": "model", "bounds": [60, 160], "step": "1/10"}, "sharp"),
        "pair": (
            {
                "mode": "form",
                "axes": ["x", "y", "E"],
                "prices": [1, 1],
                "floor": 0,
                "forms": [[[1, 0, 0, 2], [-1, 1, 1, 0]]],
                "bounds": [1, 4],
                "step": "1/100",
            },
            "sharp",
        ),
        "two": (
            {
                "mode": "form",
                "axes": ["x", "y", "E"],
                "prices": [1, 1],
                "floor": 0,
                "forms": [[[1, 0, 0, 1], [-1, 1, 0, 0]], [[1, 0, 0, 1], [-1, 0, 1, 0]]],
                "bounds": [1, 5],
                "step": "1/20",
            },
            "sharp",
        ),
        "triple": (
            {
                "mode": "form",
                "axes": ["x", "y", "z", "E"],
                "prices": [1, 1, 1],
                "floor": 0,
                "forms": [[[1, 0, 0, 0, 3], [-1, 1, 1, 1, 0]]],
                "bounds": [1, 6],
                "step": "1/100",
            },
            "sharp",
        ),
    }


def updates():
    return {
        "fine": ("pair", {"prices": [1, 2], "step": "1/10000"}, "bracket"),
        "tilted": ("pair", {"prices": [2, 19], "bounds": [1, 50], "step": "1/1000"}, "bracket"),
        "shift": ("two", {"prices": [3, 2], "floor": -2, "bounds": [-1, 5]}, "sharp"),
        "limited": ("demo", {"order": 1}, "unresolved"),
        "below": ("demo", {"bounds": [103, 103]}, "lower_bound"),
        "above": ("demo", {"bounds": [105, 105]}, "upper_bound"),
        "blank": ("demo", {"bounds": [100, 104], "budget": 0}, "unresolved"),
    }


def inputs():
    return {k: a for k, (a, _) in cases().items()} | {k: t for k, (_, t, _) in updates().items()}


def recipe():
    steps = []
    for name, (_, status) in cases().items():
        steps.append(
            f'[[steps]]\nname = "{name}"\nrun = "ratio"\nfile = "../ratio/{name}.toml"\n[steps.expect]\nstatus = "{status}"\n'
        )
    for name, (base, _, status) in updates().items():
        steps.append(
            f'[[steps]]\nname = "{name}"\nobserve = "{base}"\nfile = "../ratio/{name}.toml"\n[steps.expect]\nstatus = "{status}"\n'
        )
    return "\n".join(steps)


def load(key):
    return tomllib.loads((EX / f"{key}.toml").read_text())


if __name__ == "__main__":
    write(EX, inputs())
    FLOW.write_text(recipe())
