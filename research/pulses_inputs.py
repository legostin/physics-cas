"""Two-cell transfer spectra and four-cell neutral scattering."""

import tomllib

from .budget_inputs import ROOT
from .inputs_toml import write

EX = ROOT / "examples/pulses"
OUT = ROOT / "reports/pulses"
FLOW = ROOT / "examples/workflow/pulses.toml"


def cases():
    return {
        "demo": ({"mode": "waves"}, "possible"),
        "returns": ({"mode": "plan", "conditions": [[3, -1]], "target": 1, "last": 6}, "possible"),
        "irrational": ({"mode": "spectrum", "conditions": [[5, -1], [10, 1]]}, "possible"),
        "quartet": ({"mode": "spectrum", "conditions": [[9, 1]]}, "possible"),
        "repeat": ({"mode": "spectrum", "conditions": [[2, -1], [6, -1], [4, 1]]}, "possible"),
        "mixed": ({"mode": "spectrum", "conditions": [[6, 1]]}, "possible"),
    }


def updates():
    return {
        "short": ("returns", {"last": 5}, "excluded"),
        "conflict": ("irrational", {"conditions": [[5, -1], [10, -1]]}, "excluded"),
        "refined": ("irrational", {"digits": 15}, "possible"),
        "single": ("mixed", {"conditions": [[6, 1], [3, 1]]}, "possible"),
    }


def inputs():
    return {k: a for k, (a, _) in cases().items()} | {k: t for k, (_, t, _) in updates().items()}


def recipe():
    steps = []
    for name, (_, status) in cases().items():
        steps.append(
            f'[[steps]]\nname = "{name}"\nrun = "pulses"\nfile = "../pulses/{name}.toml"\n[steps.expect]\nstatus = "{status}"\n'
        )
    for name, (base, _, status) in updates().items():
        steps.append(
            f'[[steps]]\nname = "{name}"\nobserve = "{base}"\nfile = "../pulses/{name}.toml"\n[steps.expect]\nstatus = "{status}"\n'
        )
    return "\n".join(steps)


def load(key):
    return tomllib.loads((EX / f"{key}.toml").read_text())


if __name__ == "__main__":
    write(EX, inputs())
    FLOW.write_text(recipe())
