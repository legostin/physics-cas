"""Frozen numerical proposals, loss of extrapolation and robustness controls."""

import json
import tomllib
from fractions import Fraction as Q

from . import exposure_inputs
from .budget_inputs import RESPONSE, ROOT
from .evolve_inputs import clocks
from .inputs_toml import write
from .radiative_inputs import FOUR

OUT = ROOT / "reports/pendulum"
EX = ROOT / "examples/pendulum"
FLOW = ROOT / "examples/workflow/pendulum.toml"
FROZEN = json.loads((ROOT / "research/data/pendulum-search.json").read_text())
NAMES = ("single", "dualA", "dualB", "square", "double")
SPLIT = {p + k: (n, k) for p, n in (("early", "94"), ("all", "102")) for k in NAMES}
MATCH = tuple("all" + k for k in NAMES[1:])


def receivers():
    z = clocks("mixPPP")["channels"]
    z["E3_Cs"]["response"] = [str((Q("8.78") - Q("0.961") * k) / RESPONSE) for k in (7, 5)]
    return z


def request(n, k):
    row = FROZEN[n]["cases"][k]
    return {a: row[a] for a in ("initial", "period", "pick")} | {
        "multiplicity": "graviton",
        "momentum_ev": ["510998.949", "510998.952"],
        "matter_ev": 20000000000,
        "horizon": 3600,
        "padding": "0.005" if k == "single" else "0.003",
        "balance": True,
    }


def demo():
    src = exposure_inputs.demo()
    src["source"]["pick"] = FOUR
    return request("102", "square") | {"source": src}


def exports():
    return {
        k: ("heavy", request(*t) | {"channels": receivers()}, "bounded") for k, t in SPLIT.items()
    }


def updates():
    x = demo()["initial"]
    return {
        "noMatter": ("demo", {"matter_ev": 0}, "bounded"),
        "linear": ("demo", {"balance": False}, "open"),
        "large": ("demo", {"initial": x | {"slow": [x["slow"][0], "-0.04"]}}, "open"),
        "tight": ("demo", {"padding": "1/10000"}, "open"),
        "away": ("demo", {"period": "1/10000"}, "open"),
        "flat": ("demo", {"initial": x | {"drift": 0}}, "bounded"),
    }


def inputs():
    return {"demo": demo()} | {k: t for k, (_, t, _) in (exports() | updates()).items()}


def recipe():
    blocks = exposure_inputs.recipe().split("[[steps]]")[1:]
    include = {"heavy"}
    for body in reversed(blocks):
        z = tomllib.loads(body)
        if z["name"] in include:
            include.update(z[t] for t in ("export", "observe") if t in z)
    steps = ["[[steps]]" + b.rstrip() + "\n" for b in blocks if tomllib.loads(b)["name"] in include]

    def add(name, op, src, status, via=None):
        h = f'[[steps]]\nname = "{name}"\n{op} = "{src}"\n'
        if via:
            h += f'via = "{via}"\n'
        steps.append(h + f'file = "../pendulum/{name}.toml"\n[steps.expect]\nstatus = "{status}"\n')

    add("demo", "run", "pendulum", "bounded")
    for k, (u, _, s) in exports().items():
        add(k, "export", u, s, "pendulum")
    for k, (u, _, s) in updates().items():
        add(k, "observe", u, s)
    return "\n".join(steps)


def load(key):
    return tomllib.loads((EX / f"{key}.toml").read_text())


if __name__ == "__main__":
    write(EX, inputs())
    FLOW.write_text(recipe())
