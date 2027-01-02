"""Interval thresholds, integer witnesses, and a posteriori edge estimates."""

import tomllib

from .budget_inputs import ROOT
from .inputs_toml import write

EX = ROOT / "examples/edges"
OUT = ROOT / "reports/edges"
FLOW = ROOT / "examples/workflow/edges.toml"


def cases():
    return {
        "demo": (
            {"mode": "moments", "p": [5, 11], "q": [1, 2], "r": [1, 3], "rate": 6},
            "possible",
        ),
        "strict": (
            {"mode": "moments", "p": [5, 5], "q": [1, 1], "r": [2, 2], "rate": 6, "strict": True},
            "excluded",
        ),
        "fit": ({"mode": "wave", "epsilon": 1}, "certified"),
        "cap": ({"mode": "wave", "epsilon": "1/2", "max_mu": "1/500"}, "certified"),
        "coarse": ({"mode": "enclose", "epsilon": 1, "bits": 12, "rate": "2.270"}, "unresolved"),
        "large": ({"mode": "wave", "epsilon": "1/65536", "max_mu": "1/1000000000"}, "certified"),
    }


def updates():
    return {
        "exact": ("strict", {"strict": False}, "guaranteed"),
        "impossible": ("fit", {"rate": 2}, "excluded"),
        "unit": ("fit", {"rate": 1}, "excluded"),
        "open": ("fit", {"rate": "227/100"}, "unresolved"),
        "narrow": ("cap", {"rate": 32}, "excluded"),
        "refined": ("demo", {"p": [5, 8]}, "possible"),
        "under": ("coarse", {"bits": 18}, "below"),
        "over": ("under", {"rate": "2.271"}, "above"),
    }


def inputs():
    return {k: a for k, (a, _) in cases().items()} | {k: t for k, (_, t, _) in updates().items()}


def recipe():
    steps = []
    for name, (_, status) in cases().items():
        steps.append(
            f'[[steps]]\nname = "{name}"\nrun = "edges"\nfile = "../edges/{name}.toml"\n[steps.expect]\nstatus = "{status}"\n'
        )
    for name, (base, _, status) in updates().items():
        steps.append(
            f'[[steps]]\nname = "{name}"\nobserve = "{base}"\nfile = "../edges/{name}.toml"\n[steps.expect]\nstatus = "{status}"\n'
        )
    return "\n".join(steps)


def load(key):
    return tomllib.loads((EX / f"{key}.toml").read_text())


if __name__ == "__main__":
    write(EX, inputs())
    FLOW.write_text(recipe())
