"""Simultaneous electromagnetic and gravity tests for the complete phase library."""

import tomllib

from . import exposure_inputs
from .budget_inputs import GRAVITY, ROOT
from .inputs_toml import write

EX = ROOT / "examples/opacity"
OUT = ROOT / "reports/opacity"
FLOW = ROOT / "examples/workflow/opacity.toml"


def probe():
    return {
        "electron_ev": ["510998.949", "510998.952"],
        "gravity_floor": 3,
        "momentum_floor": 0,
        "reach": [1, "11/10", "3/2", "19/10"],
        "probe": 1,
        "stiffness": 1,
        "inverse_alpha": 138,
        "absorption": 1,
        "direct": 1,
        "fraction": "4/5",
        "strategy": "weighted",
        "max_degree": 18,
        "depth": 6,
        "axes": 0,
    }


def demo():
    return probe() | {
        "geometry": {
            "dimension": 20,
            "wrapped": 6,
            "gravity": str(GRAVITY),
            "momentum_ev": 2341173137,
            "log_radius": "1/20000",
        }
    }


def exports():
    return {
        "all" + k: ("fit" + k, probe() | {"sectors": ["hyper", "weak"]}, "excess")
        for k in exposure_inputs.library()
    }


def updates():
    return {
        "plain": ("demo", {"strategy": "plain", "reach": [1], "depth": 0}, "open"),
        "center": ("plain", {"strategy": "centered"}, "open"),
        "static": ("demo", {"depth": 0}, "open"),
        "noshift": ("demo", {"reach": [1]}, "open"),
        "gain": ("demo", {"gravity_floor": "5/2", "fraction": "19/20"}, "excess"),
        "early": (
            "demo",
            {
                "gravity_floor": "41/20",
                "fraction": 1,
                "geometry": demo()["geometry"] | {"momentum_ev": 48060},
            },
            "open",
        ),
        "near": (
            "demo",
            {"fraction": "89/125", "geometry": demo()["geometry"] | {"momentum_ev": 73060}},
            "open",
        ),
        "normal": (
            "demo",
            {
                "fraction": 1,
                "inverse_alpha": "137.035999177",
                "geometry": demo()["geometry"] | {"momentum_ev": 2300000000},
            },
            "excess",
        ),
        "rigid": ("normal", {"stiffness": 4}, "open"),
        "precise": ("demo", {"direct": "1/100"}, "excess"),
        "few": ("demo", {"axes": 1}, "open"),
        "lighter": ("demo", {"momentum_floor": 1}, "excess"),
        "half": ("demo", {"probe": "1/2"}, "open"),
        "anchor": (
            "demo",
            {
                "geometry": demo()["geometry"] | {"momentum_ev": "510998.952", "wrapped": 9},
                "momentum_floor": 1,
                "fraction": "1/3",
            },
            "excess",
        ),
    }


def inputs():
    return {"demo": demo()} | {k: t for k, (_, t, _) in (exports() | updates()).items()}


def recipe():
    blocks = exposure_inputs.recipe().split("[[steps]]")[1:]
    include = set(exposure_inputs.exports())
    for body in reversed(blocks):
        z = tomllib.loads(body)
        if z["name"] in include:
            include.update(z[t] for t in ("export", "observe") if t in z)
    steps = ["[[steps]]" + b.rstrip() + "\n" for b in blocks if tomllib.loads(b)["name"] in include]

    def add(name, op, src, status, via=None):
        h = f'[[steps]]\nname = "{name}"\n{op} = "{src}"\n'
        if via:
            h += f'via = "{via}"\n'
        steps.append(h + f'file = "../opacity/{name}.toml"\n[steps.expect]\nstatus = "{status}"\n')

    add("demo", "run", "opacity", "excess")
    for k, (u, _, s) in exports().items():
        add(k, "export", u, s, "opacity")
    for k, (u, _, s) in updates().items():
        add(k, "observe", u, s)
    return "\n".join(steps)


def load(key):
    return tomllib.loads((EX / f"{key}.toml").read_text())


if __name__ == "__main__":
    write(EX, inputs())
    FLOW.write_text(recipe())
