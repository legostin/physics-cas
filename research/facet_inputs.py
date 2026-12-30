"""Weights omitted by the straight-ray test and shifted collapse probes."""

import tomllib

from .budget_inputs import ROOT
from .inputs_toml import write

EX = ROOT / "examples/facet"
OUT = ROOT / "reports/facet"
FLOW = ROOT / "examples/workflow/facet.toml"

DEMO = ["2.02", "2.5", "2.5", 3]


def search(prices=DEMO, scale=1, cut=192, grid=1000000, p=None):
    return {
        "mode": "search",
        "prices": list(prices),
        "scale": scale,
        "cut": cut,
        "grid": grid,
        "power": p or len(prices) + 4,
    }


def anchor(a):
    seed = search()
    del seed["grid"]
    return seed | {"mode": "anchor", "squares": a}


def family(n):
    return search([1] * (n - 2) + ["1.01", "1.01"], "separate", grid=96)


def cases():
    return {
        "demo": (search(), "escape"),
        "simple": (anchor([1, 2, 2]), "escape"),
        "blind": (anchor([1, 1, 1]), "open"),
        "same": (search([2, 2, 2, 3], "separate"), "none"),
        "pair": (search([1, 2], "separate"), "none"),
        "narrow": (search(["2.01", 5, 7, 20], cut=20), "open"),
        "nineteen": (search(["2.01"] * 19), "escape"),
        "twenty": (search(["2.01"] * 20), "confined"),
        "weak": (search([1, 1, 2, 3], "separate", p=5), "escape"),
        "distinct": (search(["2.05", "2.2", 3, 4, 5], "separate", p=11), "escape"),
        "three": (family(3), "escape"),
        "many": (family(24), "escape"),
        "tiny": (search([1, 1, 1, "1.001", "1.001"], "separate", grid=10, cut=16), "open"),
    }


def exports():
    extra = {"grid": 1000000, "cut": 192, "scale": 1}
    return {
        "standard": ("baseline", extra, "confined"),
        "resolve": ("unsettled", extra, "confined"),
    }


def updates():
    return {
        "window": ("demo", {"cut": 512, "depth": 24}, "escape"),
        "through": ("demo", {"scale": "0.99"}, "escape"),
        "plus3": ("demo", {"scale": "1.03"}, "escape"),
        "plus4": ("demo", {"scale": "1.04"}, "confined"),
        "close": ("demo", {"scale": "1.03592"}, "open"),
        "deeper": ("close", {"cut": 512}, "escape"),
        "other": ("deeper", {"scale": "1.035921"}, "confined"),
        "huge": ("demo", {"prices": ["2.02", "2.5", "2.5", 1000000000]}, "escape"),
        "shuffle": ("demo", {"prices": [3, "2.5", "2.02", "2.5"]}, "escape"),
        "uniformtail": ("narrow", {"cut": 192}, "confined"),
        "invent": ("resolve", {"scale": "separate"}, "escape"),
    }


def inputs():
    return {k: a for k, (a, _) in cases().items()} | {
        k: t for k, (_, t, _) in (exports() | updates()).items()
    }


def recipe():
    steps = []

    def add(name, op, src, status, via=None, folder="facet"):
        h = f'[[steps]]\nname = "{name}"\n{op} = "{src}"\n'
        if via:
            h += f'via = "{via}"\n'
        filename = {"baseline": "balanced", "unsettled": "asymmetric"}.get(name, name)
        steps.append(
            h + f'file = "../{folder}/{filename}.toml"\n[steps.expect]\nstatus = "{status}"\n'
        )

    add("baseline", "run", "escape", "bounded", folder="escape")
    add("unsettled", "observe", "baseline", "open", folder="escape")
    for k, (_, s) in cases().items():
        add(k, "run", "facet", s)
    for k, (u, _, s) in exports().items():
        add(k, "export", u, s, "facet")
    for k, (u, _, s) in updates().items():
        add(k, "observe", u, s)
    return "\n".join(steps)


def load(key):
    return tomllib.loads((EX / f"{key}.toml").read_text())


if __name__ == "__main__":
    write(EX, inputs())
    FLOW.write_text(recipe())
