"""Synthetic standing modes and an independent complex forced solution."""

import argparse
from copy import deepcopy
from fractions import Fraction as Q

import sympy as sp

from physics_cas.drive_models import check
from physics_cas.drive_search import serialize

from .response_inputs import ROOT, UNITS, inputs, lagrangian

FREQUENCIES = {"cone": "1", "red": "7/10", "blue": "3/2", "low": "1/4"}
TRIPLE = ["blue", "low", "red"]


def actions():
    return {
        "gravity": lagrangian("A h", "k", "(vA^2+vh^2-k^2*A^2-(k^2+1/32)*h^2)/2-k*A*h/4"),
        "axion": inputs()["axion"],
    }


def menu(loss="1/32"):
    opts = {"port": "A", "units": UNITS, "loss": [["1/8", "0"], ["0", loss]]}
    return {
        "models": {
            "gravity": opts,
            "axion": dict(opts, bounds={"g": ["1/32", "3/32"], "m": ["0", "1/8"]}, squared=["g"]),
        },
        "detectors": {"diode": {"mode": "power", "gain": ["1/2", "2"], "offset": ["0", "100"]}},
        "length_over_pi": "1",
        "points": {k: ["diode", 1, z, "1/10", 1] for k, z in FREQUENCIES.items()},
        "slices": ["1"],
        "depth": 8,
        "budget": 3,
    }


def simulate(kind, z, loss="1/32", C=Q(1, 16), m=Q(1, 16)):
    """Solve in the original h, A normalization or a, A order."""
    z = sp.Rational(z)
    w = sp.I * sp.sqrt(z)
    a = 1 - z + w / 8
    h = 1 - z + w * sp.Rational(loss)
    if kind == "gravity":
        B = sp.Rational(1, 8)
        matrix = sp.Matrix([[h + 2 * B**2, 4 * B], [B, a]])
    else:
        check(kind == "axion")
        matrix = sp.Matrix([[h + m, -sp.sqrt(C) * w], [sp.sqrt(C) * w, a]])
    y = (matrix.inv() * sp.Matrix([0, 1]))[1]
    return Q(sp.simplify(y * sp.conjugate(y)))


def reveal(kind):
    return {
        "opened": {
            key: str(Q(6, 5) * simulate(kind, FREQUENCIES[key]) + 8 + delta)
            for key, delta in zip(TRIPLE, [Q(1, 20), Q(-1, 30), Q(1, 40)], strict=True)
        }
    }


def phase(coherent):
    def system(sign):
        L = lagrangian("x y", "", f"(vx^2+vy^2-3*x^2-3*y^2)/2-x*y{sign}y*vx")
        return {
            "port": "x",
            "sensor": "y",
            "units": UNITS,
            "engine": "lab",
            "model": L,
            "loss": [["1/4", "0"], ["0", "1/4"]],
        }

    detectors = {"diode": {"mode": "power", "gain": ["1/2", "2"], "offset": ["0", "1"]}}
    points = {f"power{j}": ["diode", "0", str(j), "1/100", 1] for j in (1, 3, 5)}
    if coherent:
        detectors["lockin"] = {"mode": "real", "gain": ["1/2", "2"], "offset": ["-1/50", "1/50"]}
        points["phase"] = ["lockin", "0", "5", "1/100", 2]
    return {
        "models": {"forward": system("+"), "backward": system("-")},
        "points": points,
        "detectors": detectors,
        "budget": 3,
    }


def cases():
    sources = actions()

    def full(contract):
        return contract | {
            "models": {
                name: dict(item, engine="lab", model=sources[name])
                for name, item in contract["models"].items()
            }
        }

    plan = full(menu())
    split = deepcopy(plan)
    split["detectors"] = {k: plan["detectors"]["diode"] for k in FREQUENCIES}
    for key in FREQUENCIES:
        split["points"][key][0] = key
    studies = {
        "plan": plan,
        "opened": plan | reveal("gravity"),
        "reverse": plan | reveal("axion"),
        "lossy": full(menu("1/2")) | {"budget": 4},
        "split": split | {"budget": 4},
        "blind": phase(False),
        "phase": phase(True),
    }
    return studies, {
        "gravity": sources["gravity"],
        "ports": menu(),
        "read": reveal("gravity"),
        "other": reveal("axion"),
    }


def rebuild(write=False):
    studies, parts = cases()
    for label, value in (studies | parts).items():
        path = ROOT / "power" / (label + ".toml")
        body = serialize(value)
        if write:
            path.write_text(body)
        check(path.read_text() == body)
    return studies, parts


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--write", action="store_true")
    rebuild(p.parse_args().write)
