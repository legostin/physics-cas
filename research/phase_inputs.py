"""Inputs for the positive-exposure test and information loss controls."""

import tomllib

from . import drift_inputs
from .budget_inputs import ROOT
from .inputs_toml import write

EX = ROOT / "examples/phase"
OUT = ROOT / "reports/phase"
FLOW = ROOT / "examples/workflow/phase.toml"
EXTRA = [
    ["7873/20", "3/10", "27/5", 1, "Sr1"],
    ["695/2", "3/20", "14", 1, "Sr1"],
    ["2557/10", "3/20", "38/5", 1, "Sr1"],
    ["2451/20", "3/10", "319/5", -1, "Sr1"],
    ["2249/10", "1/4", "93/5", 1, "Sr1"],
    ["618/5", "1/4", "681/10", -1, "Sr1"],
]
NAMES = ["r088", "r083", "r079", "r050", "r072", "r052"]
WINDOWS = drift_inputs.WINDOWS + EXTRA
LABELS = drift_inputs.LABELS + NAMES


def demo():
    return {
        "windows": [[t, "0.0001", y, s, "clock"] for t, y in ((0, 1), (1, 3)) for s in (-1, 1)],
        "sampling": "free",
        "baseline": [-21, 1],
        "direction": "lower",
        "pivot": 1,
        "limit": 256,
        "spread": 0,
        "bands": [
            {
                "period": ["0.999", "1.001"],
                "amplitude": 10,
                "drive": "0.01",
                "error": "0.01",
                "origin": 0,
            }
        ],
    }


def probe():
    return {
        "sampling": "free",
        "windows": WINDOWS,
        "spread": 1,
        "baseline": ["-0.035", "0.001"],
        "direction": "lower",
        "limit": 4000,
        "segments": [["5.4", 11, 80], [11, 90, 80], [90, 150, 80], [150, 460, 0]],
        "pivot": 245,
    }


def exports():
    return {"lower": ("allFive", probe(), "bounded")}


def updates():
    return {
        "up": ("demo", {"direction": "upper", "baseline": [3, 25]}, "bounded"),
        "exact": ("demo", {"baseline": [-21, 2]}, "open"),
        "wide": ("demo", {"spread": 4}, "open"),
        "few": ("lower", {"limit": 4}, "open"),
        "common": ("lower", {"spread": 0, "baseline": ["-0.035", "0.0014"]}, "bounded"),
        "upper": ("lower", {"baseline": ["0.06", "0.12"], "direction": "upper"}, "bounded"),
        "tighter": ("upper", {"spread": 0, "baseline": ["0.05", "0.075"]}, "bounded"),
        "reduced": ("lower", {"windows": drift_inputs.WINDOWS}, "open"),
        "early": ("lower", {"windows": [w for w in WINDOWS if w[-1] == "Sr1"]}, "open"),
        "large": ("lower", {"spread": 10}, "open"),
    }


def inputs():
    return {"demo": demo()} | {k: t for k, (_, t, _) in (exports() | updates()).items()}


def recipe():
    blocks = drift_inputs.recipe().split("[[steps]]")[1:]
    include = {"allFive"}
    for body in reversed(blocks):
        z = tomllib.loads(body)
        if z["name"] in include:
            include.update(z[t] for t in ("export", "observe") if t in z)
    steps = ["[[steps]]" + b.rstrip() + "\n" for b in blocks if tomllib.loads(b)["name"] in include]

    def add(name, op, src, status, via=None):
        h = f'[[steps]]\nname = "{name}"\n{op} = "{src}"\n'
        if via:
            h += f'via = "{via}"\n'
        steps.append(h + f'file = "../phase/{name}.toml"\n[steps.expect]\nstatus = "{status}"\n')

    add("demo", "run", "phase", "bounded")
    for k, (u, _, s) in exports().items():
        add(k, "export", u, s, "phase")
    for k, (u, _, s) in updates().items():
        add(k, "observe", u, s)
    return "\n".join(steps)


def load(key):
    return tomllib.loads((EX / f"{key}.toml").read_text())


if __name__ == "__main__":
    write(EX, inputs())
    FLOW.write_text(recipe())
