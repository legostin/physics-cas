"""Matter response boxes for study 088. Percentages are stress tests."""

import tomllib
from fractions import Fraction as Q
from pathlib import Path

import sympy as sp

from physics_cas.materials import rounded

from .calibrate_inputs import ISOTOPES, U, materials, mix
from .inputs_toml import write

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "reports/assay"
EX = ROOT / "examples/assay"
FLOW = ROOT / "examples/workflow/assay.toml"
BOXES = {
    "coulomb": (0, 0, 0, 10),
    "larger": (0, 0, 0, 30),
    "area": (0, 30, 0, 30),
    "ten": (10, 10, 10, 10),
    "wide": (30, 30, 30, 30),
    "fixed": (0, 0, 0, 10),
    "fixedWide": (30, 30, 30, 30),
    "forty": (40, 40, 40, 40),
}


def binding(z, a, m):
    r = Q(z, a)
    s = Q(rounded(sp.S.Zero, sp.S.One, sp.Integer(a)))
    f = 931 * a / (U * Q(m))
    return {
        "volume": -f * Q(".045"),
        "surface": f * Q(".036") * s,
        "asymmetry": f * Q(".020") * (1 - 2 * r) ** 2,
        "coulomb": f * Q(".00014") * (z - 1) * r * s,
    }


def table():
    data = materials()
    basis = {}
    for name, (z, rows) in ISOTOPES.items():
        d = data[name]
        b = mix([(Q(m) * Q(y), binding(z, a, m)) for a, m, y in rows])
        q = 1 - sum(d[k] for k in ("q", "electron", "delta"))
        basis[name] = list(map(str, (q, -d["alpha"], *b.values())))
    return basis


def scenario(key, basis):
    errors = [[str(-Q(a, 100)), str(Q(a, 100))] for a in BOXES[key]]
    n = 5 if key in ("fixed", "fixedWide") else 7
    return {
        "parameters": ["inverse", "volume", "surface", "asymmetry", "coulomb"],
        "left": [["-1/5", f"-1/{n}"], *errors],
        "right": [[f"1/{n}", "1/5"], *errors],
        "reference": ["TA6V", "PtRh"],
        "basis": basis,
        "alloys": {
            "TA6V": {"Ti": "90/100", "Al": "6/100", "V": "4/100"},
            "PtRh": {"Pt": "90/100", "Rh": "10/100"},
        },
        "rounding": [10, 100, 1000, 10000, 100000],
    }


def demo():
    return {
        "parameters": ["x"],
        "left": [[-2, -1]],
        "right": [[1, 2]],
        "reference": ["P", "O"],
        "basis": {"P": [1, 0], "O": [0, 0], "M": ["1/2", 1]},
        "rounding": [2, 5],
    }


def models():
    b = table()
    return {
        "demo": demo(),
        "touch": demo() | {"right": [[-1, 1]]},
        "noBe": scenario("wide", {k: v for k, v in b.items() if k != "Be"}),
        "three": scenario("wide", b) | {"triples": True},
    } | {k: scenario(k, b) for k in BOXES}


def load(name):
    return tomllib.loads((EX / f"{name}.toml").read_text())


def readings():
    # Synthetic unit reference. Two intervals are rounded outward around x=-1/6.
    ref = ["ref", "0.999", "1.001"]
    pair = ["Al", "Be", "-2.122", "-2.120"]
    other = ["Rh", "TA6V", "-0.741", "-0.739"]
    sample = [ref, pair, other]
    return {
        "one": [ref, pair],
        "second": [ref, other],
        "joint": sample,
        "flip": [[*r[:-2], str(-Q(r[-1])), str(-Q(r[-2]))] for r in sample],
        "direct": [ref, ["d1000", "0.007", "0.009"]],
        "silent": [["ref", -1, 1], ["d1000", -1, 1]],
        "null": [ref, ["d1000", "-0.001", "0.001"]],
        "loose": [ref, ["d1000", "-0.003", "0.003"]],
    }


EXPECTED = {
    "one": "both",
    "second": "both",
    "joint": "left",
    "flip": "left",
    "direct": "right",
    "silent": "silent",
    "null": "excluded",
    "loose": "both",
}


def inputs():
    return models() | {k: {"readings": v} for k, v in readings().items()}


def recipe():
    steps = []
    for k in inputs():
        source = 'observe = "wide"' if k in EXPECTED else 'run = "assay"'
        status = EXPECTED.get(k, "overlap" if k == "touch" else "separated")
        steps.append(
            f'[[steps]]\nname = "{k}"\n{source}\nfile = "../assay/{k}.toml"\n'
            f'[steps.expect]\nstatus = "{status}"\n'
        )
    return "\n".join(steps)


if __name__ == "__main__":
    write(EX, inputs())
    FLOW.write_text(recipe())
