"""Finite exposure tests for four groups and either residual sign."""

import tomllib

from physics_cas import predict, shield

from . import predict_inputs, torus_inputs, vacuum_inputs
from .budget_inputs import GRAVITY, RESPONSE, ROOT
from .inputs_toml import write
from .radiative_inputs import SERIES, THREE, search

OUT = ROOT / "reports/exposure"
EX = ROOT / "examples/exposure"
FLOW = ROOT / "examples/workflow/exposure.toml"


def library():
    return {
        ("plus" if sign == 1 else "minus") + k: (
            k,
            search() | {"cut": 192, "depth": 6, "scale": [0, "1/200"], "sign": sign},
        )
        for k in SERIES
        for sign in (1, -1)
    }


def request():
    return {
        "scale": [0, "1/200"],
        "gravity": str(GRAVITY),
        "response": str(RESPONSE),
        "mass_ev": 3000000000,
        "matter_ev": 20000000000,
        "kernel": "free",
        "scope": "all",
        "cut": 192,
        "stop": 10,
        "step_ev": 1000,
    }


def demo():
    # The same model as the first split 3+5 geometry in the workflow.
    root = {"format": predict.FORMAT, "input": predict_inputs.load("order_base")}
    parent = shield.generate(root, vacuum_inputs.load("srcfull"))
    vacuum = vacuum_inputs.load("scan") | {"source": parent["input"]}
    torus = torus_inputs.load("scan0") | {"source": vacuum}
    source = library()["plusscan0"][1] | {"source": torus, "pick": THREE}
    return request() | {"source": source, "scope": "minima", "mass_ev": 510998}


def controls():
    return {"demo": (demo(), "excluded")}


def exports():
    return {"fit" + k: (k, request(), "excluded") for k in library()}


def updates():
    parent = "fitplusscan0"
    return {
        "visible": (
            parent,
            {"mass_ev": 510998, "scope": "minima", "matter_ev": 200000000},
            "partial",
        ),
        "heavy": ("visible", {"matter_ev": 20000000000}, "partial"),
        "zero": ("visible", {"matter_ev": 0}, "partial"),
        "free": ("zero", {"mass_ev": 230000, "pick": THREE}, "open"),
        "uniform": ("free", {"kernel": "uniform"}, "excluded"),
        "loose": ("demo", {"cut": 24, "stop": 7}, "open"),
        "small": (parent, {"mass_ev": 8000000}, "partial"),
        "allLight": ("small", {"matter_ev": 40000000}, "excluded"),
        "passes": (parent, {"scope": "passing"}, "excluded"),
    }


def inputs():
    return (
        {k: v for k, (_, v) in library().items()}
        | {k: v for k, (v, _) in controls().items()}
        | {k: v for k, (_, v, _) in (exports() | updates()).items()}
    )


def recipe():
    steps = []

    def add(name, op, src, status, via=None):
        h = f'[[steps]]\nname = "{name}"\n{op} = "{src}"\n'
        if via:
            h += f'via = "{via}"\n'
        steps.append(h + f'file = "../exposure/{name}.toml"\n[steps.expect]\nstatus = "{status}"\n')

    for k, (_, s) in controls().items():
        add(k, "run", "exposure", s)
    include = set(SERIES)
    blocks = torus_inputs.recipe().split("[[steps]]")[1:]
    for body in reversed(blocks):
        z = tomllib.loads(body)
        if z["name"] in include:
            include.update(z[t] for t in ("export", "observe") if t in z)
    for b in blocks:
        if tomllib.loads(b)["name"] in include:
            steps.append("[[steps]]" + b.rstrip() + "\n")
    for k, (u, _) in library().items():
        add(k, "export", u, "candidate", "radiative")
    for k, (u, _, s) in exports().items():
        add(k, "export", u, s, "exposure")
    for k, (u, _, s) in updates().items():
        add(k, "observe", u, s)
    return "\n".join(steps)


def load(key):
    return tomllib.loads((EX / f"{key}.toml").read_text())


if __name__ == "__main__":
    write(EX, inputs())
    FLOW.write_text(recipe())
