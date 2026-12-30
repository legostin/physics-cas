"""Volume subtractions and shape effects in the four active geometries."""

import tomllib

from . import torus_inputs
from .budget_inputs import ROOT
from .inputs_toml import write

EX = ROOT / "examples/tension"
OUT = ROOT / "reports/tension"
FLOW = ROOT / "examples/workflow/tension.toml"


def request():
    return {
        "scale": "1/200",
        "wraps": "sectors",
        "local": "matched",
        "orientation": "signed",
        "limit": 8,
        "order": 12,
        "cut": 48,
        "depth": 96,
    }


def demo():
    return request() | {"scheme": [10, 1, 4], "wraps": "both"}


def exports():
    return {"mask" + k: (k, request(), "separated") for k in ("scan0", "scan1", "flip0", "flip1")}


def updates():
    return {
        "extra": ("maskscan1", {"wraps": "both"}, "separated"),
        "six": ("maskflip0", {"wraps": "plus"}, "separated"),
        "freedom": ("maskscan0", {"local": "both"}, "separated"),
        "same": ("demo", {"orientation": "same"}, "separated"),
        "seven": ("demo", {"limit": 7}, "open"),
        "fourth": ("six", {"limit": 4}, "open"),
        "earlytest": ("demo", {"limit": 10}, "separated"),
        "coarse": ("demo", {"cut": 24, "order": 8}, "open"),
        "rough": ("demo", {"depth": 0}, "open"),
        "tiny": ("demo", {"scale": "41/100000000"}, "separated"),
    }


def inputs():
    return {"demo": demo()} | {k: t for k, (_, t, _) in (exports() | updates()).items()}


def recipe():
    blocks = torus_inputs.recipe().split("[[steps]]")[1:]
    include = {u for u, _, _ in exports().values()}
    for body in reversed(blocks):
        z = tomllib.loads(body)
        if z["name"] in include:
            include.update(z[t] for t in ("export", "observe") if t in z)
    steps = ["[[steps]]" + b.rstrip() + "\n" for b in blocks if tomllib.loads(b)["name"] in include]

    def add(name, op, src, status, via=None):
        h = f'[[steps]]\nname = "{name}"\n{op} = "{src}"\n'
        if via:
            h += f'via = "{via}"\n'
        steps.append(h + f'file = "../tension/{name}.toml"\n[steps.expect]\nstatus = "{status}"\n')

    add("demo", "run", "tension", "separated")
    for k, (u, _, s) in exports().items():
        add(k, "export", u, s, "tension")
    for k, (u, _, s) in updates().items():
        add(k, "observe", u, s)
    return "\n".join(steps)


def load(key):
    return tomllib.loads((EX / f"{key}.toml").read_text())


if __name__ == "__main__":
    write(EX, inputs())
    FLOW.write_text(recipe())
