"""Study 041. Forced responses computed directly in the two unreduced systems."""

import argparse
import tomllib
from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path

import sympy as sp

from physics_cas.drive_models import check
from physics_cas.drive_search import serialize

ROOT = Path(__file__).resolve().parents[1] / "examples"
UNITS = [[0, 0, -2, 0], [0, 0, 0, 0]]
POINTS = {
    "cal": ["1", "1", "1/10000", 1],
    "cone": ["4", "4", "1/10000", 1],
    "red": ["1", "7/10", "1/10000", 1],
    "blue": ["1", "3/2", "1/10000", 1],
    "cold": ["4", "3", "1/10000", 2],
    "warm": ["4", "5", "1/10000", 2],
    "dark": ["1", "7", "1/10000", 1],
    "near": ["1", "3/4", "1/10000", 1],
}


def load(name):
    return tomllib.loads((ROOT / (name + ".toml")).read_text())


def lagrangian(names, params, expr):
    return {
        "kind": "lagrangian",
        "variables": names.split(),
        "parameters": params.split(),
        "lagrangian": expr,
    }


def inputs():
    return {
        "axion": lagrangian("A a", "q g m", "(vA^2+va^2-q*A^2-(q+m)*a^2)/2+g*a*vA"),
        "hidden": lagrangian(
            "A h d", "k", "(vA^2+vh^2+vd^2-k^2*A^2-(k^2+1/32)*h^2-7*d^2)/2-k*A*h/4"
        ),
        "gravity": load("waves/fit"),
    }


def channel(b, c, **options):
    return {"units": UNITS, "source": b.split(), "readout": c.split(), **options}


def setup():
    return {
        "models": {
            "axion": channel(
                "1 0", "1 0", bounds={"g": ["1/32", "3/32"], "m": ["0", "1/8"]}, squared=["g"]
            ),
            "hidden": channel("1 0 0", "1 0 0"),
            "gravity": channel("0 1", "-1/8 1"),
        },
        "lines": {"cone": "q"},
        "points": POINTS,
        "budget": 2,
        "data": {"cal": "-1/2"},
    }


def simulate(key, kind):
    q, z = map(sp.Rational, POINTS[key][:2])
    k, omega = sp.sqrt(q), sp.sqrt(z)
    B = sp.Rational(1, 8)
    if kind == "gravity":
        # Original h, A standing-wave amplitudes. Drive the Maxwell equation.
        matrix = sp.Matrix([[q + 2 * B**2 - z, 4 * B * k], [B * k, q - z]])
    else:
        check(kind == "axion")
        # Time convention exp(i omega t). Drive A, use the same harmonic source.
        matrix = sp.Matrix(
            [[q + sp.Rational(1, 32) - z, -sp.I * omega / 4], [sp.I * omega / 4, q - z]]
        )
    x = matrix.inv() * sp.Matrix([0, 1])
    return Q(sp.simplify(x[1]))


def reveal(kind):
    return {
        "opened": {
            k: str(simulate(k, kind) + e) for k, e in (("blue", Q(1, 25000)), ("red", Q(-1, 30000)))
        }
    }


def oscillator(tilt):
    single = lagrangian("u", "", "(vu^2-237*u^2/4)/2")
    return {
        "models": {
            "feedback": channel(
                "3 0" if tilt else "3 1", "1/3 0", engine="feedback", model=load("feedback/exact")
            ),
            "simple": channel("1", "1", engine="lab", model=single, scales=["1", "2", "1", "4"]),
        },
        "points": {"low": ["0", "7", "1/100", 1], "zero": ["0", "0", "1/100", 1]},
        "budget": 1,
    }


def cases():
    sources = inputs()
    template = setup()
    models = {
        name: dict(spec, model=sources[name], engine="waves" if name == "gravity" else "lab")
        for name, spec in template["models"].items()
    }
    plan = template | {"models": models}
    fixed = deepcopy(plan)
    fixed["models"].pop("hidden")
    fixed["models"]["axion"] = channel(
        "1 0",
        "1 0",
        engine="lab",
        model=lagrangian("A a", "q", "(vA^2+va^2-q*A^2-(q+1/32)*a^2)/2+a*vA/4"),
    )
    fixed["lines"] = {}
    fixed["budget"] = 0
    wide = deepcopy(plan)
    wide["models"]["axion"]["slack"] = "3"
    studies = {
        "plan": plan,
        "opened": plan | reveal("gravity"),
        "reverse": plan | reveal("axion"),
        "fixed": fixed,
        "wide": wide,
        "oscillator": oscillator(False),
        "tilted": oscillator(True),
    }
    parts = {k: sources[k] for k in ("axion", "hidden")}
    return studies, parts | {
        "channels": template,
        "read": reveal("gravity"),
        "other": reveal("axion"),
    }


def rebuild(write=False):
    studies, parts = cases()
    for label, value in (studies | parts).items():
        path = ROOT / "response" / (label + ".toml")
        text = serialize(value)
        if write:
            path.write_text(text)
        check(path.read_text() == text)
    return studies, parts


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--write", action="store_true")
    rebuild(p.parse_args().write)
