"""Reusable search limits and targeted checks of the extremal geometries."""

import tomllib

from .inputs_toml import write
from .torus_inputs import ROOT, example
from .torus_inputs import recipe as prior

OUT = ROOT / "reports/radiative"
EX = ROOT / "examples/radiative"
FLOW = ROOT / "examples/workflow/radiative.toml"
THREE = [1, 1, 2, 2, 3, 5, -1, -1]
FOUR = [1, 1, 1, 2, 4, 5, 1, -1]
TEN = [1, 0, 1, 1, 10, 1, 4, 1, -1]
TILT = [1, 0, 2, 1, 10, 1, 2, 1, -1]
ALIGN = [1, 2, 1, 1, 10, 1, 8, 1, -1]
SERIES = ["scan0", "scan1", "flip0", "flip1"]


def search():
    return {
        "extra": 10,
        "winding": 2,
        "scale": [0, "1/5000"],
        "weight": [0, 1],
        "sign": 1,
        "cut": 96,
        "depth": 5,
    }


def demo():
    return search() | {"source": example(), "weight": [0, 0], "pick": FOUR}


def controls():
    return {"demo": (demo(), "candidate")}


def exports():
    return {"find" + k: (k, search(), "candidate") for k in SERIES}


def updates():
    k = "findscan0"
    target = {"cut": 192, "depth": 6, "scale": [0, "1/200"]}
    stress = {"weight": [0, "2400000000000000000"], "scale": [0, "1/1000000"]}
    return {
        "few": (k, {"extra": 7}, "excluded"),
        "negative": (k, {"sign": -1}, "candidate"),
        "wide": (k, target, "candidate"),
        "edge": ("wide", {"scale": ["1/200", "1/200"]}, "candidate"),
        "three": ("wide", {"pick": THREE}, "candidate"),
        "four": ("wide", {"pick": FOUR}, "candidate"),
        "loopThree": ("three", {"weight": [0, 0]}, "candidate"),
        "loopFour": ("four", {"weight": [0, 0]}, "candidate"),
        "heavyThree": ("three", stress, "candidate"),
        "heavyFour": ("four", stress, "candidate"),
        "heavyTen": ("wide", stress | {"pick": TEN}, "candidate"),
        "ten": (k, {"pick": TEN}, "candidate"),
        "saddle": (k, {"pick": TEN[:-1] + [1]}, "excluded"),
        "tilt": (k, {"pick": TILT}, "candidate"),
        "align": (k, {"pick": ALIGN}, "excluded"),
        "coarse": ("four", {"depth": 0}, "open"),
    }


def inputs():
    return {k: m for k, (m, _) in controls().items()} | {
        k: m for k, (_, m, _) in (exports() | updates()).items()
    }


def recipe():
    steps = []

    def add(k, op, src, status):
        h = f'[[steps]]\nname = "{k}"\n{op} = "{src}"\n'
        if op == "export":
            h += 'via = "radiative"\n'
        steps.append(h + f'file = "../radiative/{k}.toml"\n[steps.expect]\nstatus = "{status}"\n')

    for k, (_, s) in controls().items():
        add(k, "run", "radiative", s)
    include = {src for src, _, _ in exports().values()}
    blocks = prior().split("[[steps]]")[1:]
    for body in reversed(blocks):
        z = tomllib.loads(body)
        if z["name"] in include:
            include.update(z[t] for t in ("export", "observe") if t in z)
    for b in blocks:
        if tomllib.loads(b)["name"] in include:
            steps.append("[[steps]]" + b.rstrip() + "\n")
    for k, (u, _, s) in exports().items():
        add(k, "export", u, s)
    for k, (u, _, s) in updates().items():
        add(k, "observe", u, s)
    return "\n".join(steps)


def load(key):
    return tomllib.loads((EX / f"{key}.toml").read_text())


if __name__ == "__main__":
    write(EX, inputs())
    FLOW.write_text(recipe())
