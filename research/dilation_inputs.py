"""Search for exponents and measure both couplings in the same certified well."""

import tomllib

from .budget_inputs import ROOT
from .inputs_toml import write

EX = ROOT / "examples/dilation"
OUT = ROOT / "reports/dilation"
FLOW = ROOT / "examples/workflow/dilation.toml"


from physics_cas.dilation_search import BULK, CROSS, LEADING, SQUARE, WALL

REF = [1681871, 8276, 185, 123, 1243, 93, 196]


def cases():
    return {
        "demo": (
            {
                "mode": "search",
                "nuisance": LEADING,
                "negative": CROSS,
                "positive": SQUARE,
                "probes": [BULK, WALL],
            },
            "separated",
        ),
        "simple": (
            {
                "mode": "search",
                "nuisance": [[1], [2]],
                "negative": [3],
                "positive": [4],
                "probes": [["3/2"], [2], [-1]],
            },
            "separated",
        ),
        "origin": ({"mode": "minimum", "raw": [4, 4, -4, -4, 79968], "seed": REF}, "minimum"),
    }


def updates():
    return {
        "bulk": ("demo", {"nuisance": LEADING + [BULK], "probes": []}, "unresolved"),
        "wall": ("demo", {"nuisance": LEADING + [WALL], "probes": []}, "unresolved"),
        "both": ("demo", {"nuisance": LEADING + [BULK, WALL], "probes": []}, "unresolved"),
        "inside": ("simple", {"nuisance": [[1], [2], ["3/2"]]}, "unresolved"),
        "middle": ("origin", {"raw": [-4, 4, 4, -4, 79856]}, "minimum"),
        "small": (
            "origin",
            {"raw": [-84, 4, 20, -4, 64456], "seed": [1816335, 6732, 177, 129, 1174, 107, 193]},
            "minimum",
        ),
    }


def inputs():
    return {k: a for k, (a, _) in cases().items()} | {k: t for k, (_, t, _) in updates().items()}


def recipe():
    steps = []
    for name, (_, status) in cases().items():
        steps.append(
            f'[[steps]]\nname = "{name}"\nrun = "dilation"\nfile = "../dilation/{name}.toml"\n[steps.expect]\nstatus = "{status}"\n'
        )
    for name, (base, _, status) in updates().items():
        steps.append(
            f'[[steps]]\nname = "{name}"\nobserve = "{base}"\nfile = "../dilation/{name}.toml"\n[steps.expect]\nstatus = "{status}"\n'
        )
    return "\n".join(steps)


def load(key):
    return tomllib.loads((EX / f"{key}.toml").read_text())


if __name__ == "__main__":
    write(EX, inputs())
    FLOW.write_text(recipe())
