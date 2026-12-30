"""Finite certificates, separating probes and blinded inverse tests."""

import tomllib
from itertools import product
from math import prod

from .budget_inputs import ROOT
from .inputs_toml import write

EX = ROOT / "examples/deform"
OUT = ROOT / "reports/deform"
FLOW = ROOT / "examples/workflow/deform.toml"

A = [-9, -5, -1, 7, 8]
B = [-8, -7, 1, 5, 9]
C = [-8, -5, -3, 3, 5, 8]
D = [-7, -7, 0, 0, 7, 7]


def signal(a, q):
    return {"mode": "measure", "grid": q, "cut": 192, "through": len(a), "values": a}


def coefficients(n, m):
    return {"mode": "coefficient", "dimension": n, "order": m}


def scalar(x, y, q=1):
    return {
        "mode": "compare",
        "left": [[f"{u}/{q}"] for u in x],
        "right": [[f"{u}/{q}"] for u in y],
        "through": len(x),
    }


def parity(d):
    cube = list(product((-1, 1), repeat=d))
    return {
        "mode": "compare",
        "left": [list(v) for v in cube if prod(v) > 0],
        "right": [list(v) for v in cube if prod(v) < 0],
        "through": d,
    }


def cases():
    return {
        "demo": (scalar(A, B, 9), "distinct"),
        "six": (scalar(C, D, 8), "distinct"),
        "mixed": (parity(4), "distinct"),
        "trace": (scalar([0, 1, 2], [0, 0, 2]), "distinct"),
        "table": ({"mode": "theorem"}, "bounded"),
        "limit": (coefficients(128, 127), "signed"),
        "edge": (coefficients(16, 16), "signed"),
        "small": (coefficients(3, 3), "signed"),
        "measure5": (signal(A, 9), "predicted"),
        "measure6": (signal(C, 8), "predicted"),
        "volume": (signal([1, -2, 2, 1, 0], 3), "predicted"),
        "resolution": (
            {"mode": "precision", "dimension": 5, "fields": 1, "epsilon": f"1/{10**18}"},
            "bounded",
        ),
    }


def inputs_for(k, res="1/10"):
    return {"mode": "recover", "through": k, "resolution": res, "cut": 192, "show": 4}


def exports():
    return {
        "order4": ("measure5", inputs_for(4), "multiple"),
        "order5": ("measure5", inputs_for(5), "identified"),
        "order6": ("measure6", inputs_for(6), "identified"),
        "varying": ("volume", inputs_for(3), "identified"),
        "coarse": ("measure5", inputs_for(5, "10"), "multiple"),
        "local": ("unfiltered", {"mode": "coefficient"}, "signed"),
    }


def updates():
    return {
        "blind": ("mixed", {"through": 3}, "unresolved"),
        "exchange": ("demo", {"right": [[f"{k}/9"] for k in reversed(A)]}, "permutation"),
        "shallow": ("order5", {"cut": 64}, "open"),
        "wrong": ("order5", {"ratios": [["0", "0"], ["-1", "-1/2"]]}, "excluded"),
        "tighter": ("resolution", {"epsilon": f"1/{10**23}"}, "bounded"),
        "joint": ("resolution", {"fields": 2}, "bounded"),
        "large": ("resolution", {"dimension": 10, "fields": 3}, "trivial"),
    }


def inputs():
    return {k: a for k, (a, _) in cases().items()} | {
        k: t for k, (_, t, _) in (exports() | updates()).items()
    }


def recipe():
    steps = []

    def add(name, op, src, status, via=None, folder="deform"):
        h = f'[[steps]]\nname = "{name}"\n{op} = "{src}"\n'
        if via:
            h += f'via = "{via}"\n'
        steps.append(h + f'file = "../{folder}/{name}.toml"\n[steps.expect]\nstatus = "{status}"\n')

    add("eleven", "run", "twins", "signed", folder="twins")
    add("unfiltered", "observe", "eleven", "open", folder="twins")
    for k, (_, s) in cases().items():
        add(k, "run", "deform", s)
    for k, (u, _, s) in exports().items():
        add(k, "export", u, s, "deform")
    for k, (u, _, s) in updates().items():
        add(k, "observe", u, s)
    return "\n".join(steps)


def load(key):
    return tomllib.loads((EX / f"{key}.toml").read_text())


if __name__ == "__main__":
    write(EX, inputs())
    FLOW.write_text(recipe())
