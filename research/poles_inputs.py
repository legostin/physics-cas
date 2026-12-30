"""Four-dimensional partial waves with an explicit compact geometry."""

import tomllib

from . import phase_inputs
from .budget_inputs import ROOT
from .inputs_toml import write

EX = ROOT / "examples/poles"
OUT = ROOT / "reports/poles"
FLOW = ROOT / "examples/workflow/poles.toml"
MEV = 10**6


def probe():
    return {
        "bins": ["3/4", "4/5", "17/20", "9/10", "23/25", "47/50", "19/20", "24/25", "97/100"],
        "fractions": ["1/4", "1/3", "2/5", "9/20", "47/100", "12/25", "49/100"],
        "retention": [1, "1/10", "1/1000"],
        "step_ev": MEV,
        "steps": 10000,
        "targets_ev": [
            k * MEV
            for k in (9, 20, 60, 75, 76, 78, 80, 82, 90, 96, 98, 100, 102, 110, 120, 130, 150, 200)
        ],
        "channel": "tower",
        "sectors": ["hyper", "weak"],
        "count": "cells",
        "weighting": "single",
        "width": 0,
    }


def exact(steps=150):
    return {
        "count": "theta",
        "steps": steps,
        "targets_ev": [k for k in probe()["targets_ev"] if k <= steps * MEV],
    }


def geometry(n):
    return {
        "dimension": n,
        "wrapped": 9,
        "log_radius": "1/100",
        "momentum_ev": ["510998.949", "510998.952"],
        "gravity": "66743/1000000000000000",
    }


def demo():
    x = probe()
    x.pop("sectors")
    return x | exact() | {"weighting": "nested", "geometry": geometry(19)}


def exports():
    return {"tower": ("common", probe(), "excess")}


def updates():
    return {
        "loose": ("demo", {"geometry": geometry(20)}, "excess"),
        "cutoff": ("tower", exact(60), "open"),
        "zero": ("tower", {"channel": "zero"}, "excess"),
        "point": ("tower", {"channel": "point"}, "excess"),
        "bulk": ("tower", {"channel": "bulk"}, "open"),
        "theta": ("tower", exact(), "excess"),
        "weighted": ("theta", {"weighting": "nested"}, "excess"),
        "narrow": ("weighted", {"width": "1/100"}, "excess"),
        "broad": ("weighted", {"width": 1}, "excess"),
    }


def inputs():
    return {"demo": demo()} | {k: t for k, (_, t, _) in (exports() | updates()).items()}


def recipe():
    blocks = phase_inputs.recipe().split("[[steps]]")[1:]
    include = {"common"}
    for body in reversed(blocks):
        z = tomllib.loads(body)
        if z["name"] in include:
            include.update(z[t] for t in ("export", "observe") if t in z)
    steps = ["[[steps]]" + b.rstrip() + "\n" for b in blocks if tomllib.loads(b)["name"] in include]

    def add(name, op, src, status, via=None):
        h = f'[[steps]]\nname = "{name}"\n{op} = "{src}"\n'
        if via:
            h += f'via = "{via}"\n'
        steps.append(h + f'file = "../poles/{name}.toml"\n[steps.expect]\nstatus = "{status}"\n')

    add("demo", "run", "poles", "excess")
    for k, (u, _, s) in exports().items():
        add(k, "export", u, s, "poles")
    for k, (u, _, s) in updates().items():
        add(k, "observe", u, s)
    return "\n".join(steps)


def load(key):
    return tomllib.loads((EX / f"{key}.toml").read_text())


if __name__ == "__main__":
    write(EX, inputs())
    FLOW.write_text(recipe())
