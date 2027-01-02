"""Construct smooth waves and minimize the largest unobserved interval."""

import tomllib

from .budget_inputs import ROOT
from .inputs_toml import write

EX = ROOT / "examples/beams"
OUT = ROOT / "reports/beams"
FLOW = ROOT / "examples/workflow/beams.toml"


def cases():
    return {
        "demo": (
            {"mode": "schedule", "windows": [[0, "1/4"], [1, "3/2"], [3, "13/4"]], "extra": 5},
            "blind",
        ),
        "empty": ({"mode": "schedule"}, "blind"),
        "contact": (
            {"mode": "schedule", "windows": [[3, 4], [0, 1], ["1/2", 3], [2, 2]]},
            "covered",
        ),
        "nested": (
            {
                "mode": "schedule",
                "windows": [[0, 0], ["1/3", 1], [4, 4], [2, 2], ["1/2", "3/4"], [2, 2]],
                "extra": 4,
            },
            "blind",
        ),
        "design": ({"mode": "design", "epsilon": 1}, "certified"),
        "edge": ({"mode": "design", "epsilon": "1/2", "rate": "69/2"}, "unresolved"),
        "weak": ({"mode": "design", "epsilon": "1/65536"}, "certified"),
    }


def updates():
    return {
        "covered": ("contact", {"extra": 10}, "covered"),
        "thirds": ("empty", {"extra": 2}, "blind"),
        "single": ("demo", {"extra": 1}, "blind"),
        "smaller": ("design", {"rate": 8}, "unresolved"),
        "fractional": ("edge", {"rate": "173/5"}, "certified"),
    }


def inputs():
    return {k: a for k, (a, _) in cases().items()} | {k: t for k, (_, t, _) in updates().items()}


def recipe():
    steps = []
    for name, (_, status) in cases().items():
        steps.append(
            f'[[steps]]\nname = "{name}"\nrun = "beams"\nfile = "../beams/{name}.toml"\n[steps.expect]\nstatus = "{status}"\n'
        )
    for name, (base, _, status) in updates().items():
        steps.append(
            f'[[steps]]\nname = "{name}"\nobserve = "{base}"\nfile = "../beams/{name}.toml"\n[steps.expect]\nstatus = "{status}"\n'
        )
    return "\n".join(steps)


def load(key):
    return tomllib.loads((EX / f"{key}.toml").read_text())


if __name__ == "__main__":
    write(EX, inputs())
    FLOW.write_text(recipe())
