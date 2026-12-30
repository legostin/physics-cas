"""Charge localization and low-mass channels for the compact-vector hypothesis."""

import tomllib

from . import poles_inputs
from .budget_inputs import ROOT
from .inputs_toml import write

EX = ROOT / "examples/sumrule"
OUT = ROOT / "reports/sumrule"
FLOW = ROOT / "examples/workflow/sumrule.toml"


def probe():
    return {
        "electron_ev": ["510998.949", "510998.952"],
        "inverse_alpha": 138,
        "stiffness": 1,
        "max_degree": 8,
        "direct": [0, "0.0000001", "1/10000", "1/100", "1/10", 1],
        "limits_ev": [1400000, 1450000, 1500000, 1750000, 2000000, 2500000, 3000000],
        "axes": 0,
        "strategy": "combine",
        "vp_fraction": 1,
        "tolerance": "0.00000000001",
    }


def demo():
    return probe() | {"geometry": {"wrapped": 9, "kk_ev": [510998, 511000]}, "limits_ev": [2000000]}


def exports():
    return {"joint": ("weighted", probe(), "excess")}


def updates():
    low = {"limits_ev": [2000000]}
    return {
        "axis": ("joint", low | {"axes": 1}, "excess"),
        "one": ("joint", low | {"max_degree": 1}, "excess"),
        "single": ("joint", low | {"strategy": "single"}, "excess"),
        "light": ("joint", {"limits_ev": [1400000]}, "open"),
        "stiff": ("joint", low | {"stiffness": 3}, "open"),
        "higher": ("stiff", {"limits_ev": [3000000]}, "excess"),
        "far": ("higher", {"stiffness": 8}, "open"),
        "loss": ("joint", low | {"vp_fraction": "1/10000"}, "excess"),
        "silent": ("joint", low | {"vp_fraction": 0}, "open"),
        "allow": ("joint", low | {"tolerance": "0.000001"}, "open"),
    }


def inputs():
    return {"demo": demo()} | {k: t for k, (_, t, _) in (exports() | updates()).items()}


def recipe():
    blocks = poles_inputs.recipe().split("[[steps]]")[1:]
    include = {"weighted"}
    for body in reversed(blocks):
        z = tomllib.loads(body)
        if z["name"] in include:
            include.update(z[t] for t in ("export", "observe") if t in z)
    steps = ["[[steps]]" + b.rstrip() + "\n" for b in blocks if tomllib.loads(b)["name"] in include]

    def add(name, op, src, status, via=None):
        h = f'[[steps]]\nname = "{name}"\n{op} = "{src}"\n'
        if via:
            h += f'via = "{via}"\n'
        steps.append(h + f'file = "../sumrule/{name}.toml"\n[steps.expect]\nstatus = "{status}"\n')

    add("demo", "run", "sumrule", "excess")
    for k, (u, _, s) in exports().items():
        add(k, "export", u, s, "sumrule")
    for k, (u, _, s) in updates().items():
        add(k, "observe", u, s)
    return "\n".join(steps)


def load(key):
    return tomllib.loads((EX / f"{key}.toml").read_text())


if __name__ == "__main__":
    write(EX, inputs())
    FLOW.write_text(recipe())
