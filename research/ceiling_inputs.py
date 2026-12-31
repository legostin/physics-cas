"""Cubic obstruction and independent quartic stability controls."""

import tomllib

from .budget_inputs import ROOT
from .inputs_toml import write

EX = ROOT / "examples/ceiling"
OUT = ROOT / "reports/ceiling"
FLOW = ROOT / "examples/workflow/ceiling.toml"


def quartic(mix):
    return [
        [1, 2, 0, 0],
        [1, 0, 2, 0],
        [1, 0, 0, 2],
        [mix, 1, 1, 0],
        [mix, 1, 0, 1],
        [mix, 0, 1, 1],
    ]


def cases():
    return {
        "demo": ({"mode": "model", "factor": 96}, "proved"),
        "matter": (
            {
                "mode": "form",
                "axes": ["phi2", "chi2", "psi2"],
                "terms": quartic("-9/10"),
                "goal": "positive",
                "order": 2,
            },
            "proved",
        ),
        "pair": (
            {
                "mode": "form",
                "axes": ["phi2", "chi2"],
                "terms": [[1, 2, 0], [1, 0, 2], ["-11/10", 1, 1]],
                "goal": "positive",
            },
            "proved",
        ),
    }


def updates():
    return {
        "edge": ("demo", {"factor": "96.53"}, "proved"),
        "outside": ("edge", {"factor": "96.54"}, "counterexample"),
        "integer": ("demo", {"factor": 97}, "counterexample"),
        "short": ("demo", {"depth": 1}, "unresolved"),
        "small": ("short", {"depth": 2, "order": 1}, "proved"),
        "flat": ("matter", {"terms": quartic(-1), "goal": "nonnegative"}, "proved"),
        "zero": ("flat", {"goal": "positive"}, "counterexample"),
        "triple": ("matter", {"terms": quartic("-11/10")}, "counterexample"),
    }


def inputs():
    return {k: a for k, (a, _) in cases().items()} | {k: t for k, (_, t, _) in updates().items()}


def recipe():
    steps = []
    for name, (_, status) in cases().items():
        steps.append(
            f'[[steps]]\nname = "{name}"\nrun = "ceiling"\nfile = "../ceiling/{name}.toml"\n[steps.expect]\nstatus = "{status}"\n'
        )
    for name, (base, _, status) in updates().items():
        steps.append(
            f'[[steps]]\nname = "{name}"\nobserve = "{base}"\nfile = "../ceiling/{name}.toml"\n[steps.expect]\nstatus = "{status}"\n'
        )
    return "\n".join(steps)


def load(key):
    return tomllib.loads((EX / f"{key}.toml").read_text())


if __name__ == "__main__":
    write(EX, inputs())
    FLOW.write_text(recipe())
