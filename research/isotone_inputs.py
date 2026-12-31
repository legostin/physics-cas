"""Quantized witnesses, interval data and exact controls."""

import tomllib

from .budget_inputs import ROOT
from .inputs_toml import write

EX = ROOT / "examples/isotone"
OUT = ROOT / "reports/isotone"
FLOW = ROOT / "examples/workflow/isotone.toml"


def cases():
    return {
        "demo": (
            {
                "mode": "scan",
                "energy": "local",
                "strategy": "tight",
                "ppm": 1000,
                "positive": False,
            },
            "excluded",
        ),
        "pairs": (
            {
                "mode": "lattice",
                "energy": "local",
                "sectors": [[-19, 79142], [-7, 79854], [93, 66318], [103, 64098]],
            },
            "compatible",
        ),
        "numbers": (
            {
                "mode": "table",
                "rows": [[4, 12, 4], [1, 7, 1], [11, 16, 16], [3, 6, 12], [2, 8, 14]],
            },
            "excluded",
        ),
    }


def updates():
    return {
        "fixed": ("demo", {"energy": "reference"}, "excluded"),
        "positive": ("demo", {"positive": True, "ppm": 3000}, "excluded"),
        "robust": ("demo", {"strategy": "robust"}, "excluded"),
        "wide": ("robust", {"ppm": 10000}, "excluded"),
        "repeat": ("numbers", {"rows": [[1, 1], [1, 3]]}, "excluded"),
        "overlap": ("numbers", {"rows": [[[1, 2], 1], [[1, 2], 3]]}, "unresolved"),
        "three": (
            "numbers",
            {"rows": [[1, 1, 2, 1], [2, [2, 3], 1, 4], ["7/2", 4, 3, "4.5"]]},
            "compatible",
        ),
    }


def inputs():
    return {k: a for k, (a, _) in cases().items()} | {k: t for k, (_, t, _) in updates().items()}


def recipe():
    steps = []
    for name, (_, status) in cases().items():
        steps.append(
            f'[[steps]]\nname = "{name}"\nrun = "isotone"\nfile = "../isotone/{name}.toml"\n[steps.expect]\nstatus = "{status}"\n'
        )
    for name, (base, _, status) in updates().items():
        steps.append(
            f'[[steps]]\nname = "{name}"\nobserve = "{base}"\nfile = "../isotone/{name}.toml"\n[steps.expect]\nstatus = "{status}"\n'
        )
    return "\n".join(steps)


def load(key):
    return tomllib.loads((EX / f"{key}.toml").read_text())


if __name__ == "__main__":
    write(EX, inputs())
    FLOW.write_text(recipe())
