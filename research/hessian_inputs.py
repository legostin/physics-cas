"""Revisit the full signed catalogue, then use only the five fixed calibrations."""

import tomllib

from . import exposure_inputs, pendulum_inputs
from .budget_inputs import ROOT
from .inputs_toml import write

EX = ROOT / "examples/hessian"
OUT = ROOT / "reports/hessian"
FLOW = ROOT / "examples/workflow/hessian.toml"
PAIR = [1, 0, 2, 2, 5, 5, 1, 1]


def request():
    return {"symmetry": "all", "scale": "1/200", "matter_ev": 8000000, "period": 7600}


def demo():
    return request() | {"model": "exposure", "source": exposure_inputs.demo()}


def exports():
    return {"rank" + k: ("fit" + k, request(), "mixed") for k in exposure_inputs.library()} | {
        "mass" + k: ("all" + k, request(), "fixed") for k in pendulum_inputs.NAMES
    }


def updates():
    return {
        "common": ("rankplusscan0", {"pick": PAIR}, "fixed"),
        "apart": ("common", {"symmetry": "blocks"}, "free"),
        "opposite": ("common", {"pick": PAIR[:-1] + [-1]}, "free"),
        "independent": ("rankplusflip0", {"symmetry": "blocks"}, "mixed"),
        "quiet": ("demo", {"matter_ev": 0}, "fixed"),
        "below": ("demo", {"matter_ev": 347434}, "fixed"),
        "above": ("demo", {"matter_ev": 347435}, "fixed"),
        "small": ("demo", {"scale": "1/100000000"}, "fixed"),
    }


def inputs():
    return {"demo": demo()} | {k: t for k, (_, t, _) in (exports() | updates()).items()}


def recipe():
    prior = exposure_inputs.recipe().split("[[steps]]")[1:]
    trials = pendulum_inputs.recipe().split("[[steps]]")[1:]
    include = {u for u, _, _ in exports().values()} | {"zero"}
    blocks = prior + [
        b
        for b in trials
        if tomllib.loads(b)["name"] in include and tomllib.loads(b).get("via") == "pendulum"
    ]
    for body in reversed(blocks):
        z = tomllib.loads(body)
        if z["name"] in include:
            include.update(z[t] for t in ("export", "observe") if t in z)
    steps = ["[[steps]]" + b.rstrip() + "\n" for b in blocks if tomllib.loads(b)["name"] in include]

    def add(name, op, src, status, via=None):
        h = f'[[steps]]\nname = "{name}"\n{op} = "{src}"\n'
        if via:
            h += f'via = "{via}"\n'
        steps.append(h + f'file = "../hessian/{name}.toml"\n[steps.expect]\nstatus = "{status}"\n')

    add("demo", "run", "hessian", "fixed")
    for k, (u, _, s) in exports().items():
        add(k, "export", u, s, "hessian")
    for k, (u, _, s) in updates().items():
        add(k, "observe", u, s)
    return "\n".join(steps)


def load(key):
    return tomllib.loads((EX / f"{key}.toml").read_text())


if __name__ == "__main__":
    write(EX, inputs())
    FLOW.write_text(recipe())
