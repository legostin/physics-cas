"""Scalar and ratio restrictions, blind weighted sums and cancellation controls."""

import tomllib
from pathlib import Path

from .inputs_toml import write

ROOT = Path(__file__).resolve().parents[1]
EX = ROOT / "examples/separate"
FLOW = ROOT / "examples/workflow/separate.toml"
OUT = ROOT / "reports/duo"

RATIO = {
    "latent": ["z", "t"],
    "parameters": ["k", "l", "m"],
    "profiles": ["(k^2-z*(k*l+2*t^2-m*t))/t", "(l^2*z-(k*l+2*t^2-m*t))/(z*t)"],
    "logarithmic": {"ratio": "z"},
}
SOURCE = {
    "latent": ["p", "q"],
    "parameters": ["m"],
    "profiles": ["p", "q"],
    "additive": {"second": "(p+q-2*m)/(p*q-m^2)"},
}
LIGHT = {"latent": ["s", "t"], "profiles": ["s+t", "s-t"]}
BOOST = {"latent": ["g", "b"], "profiles": ["g*b", "g/b"]}
CASES = {
    "ratio": (None, RATIO, "conditional"),
    "quiet": ("ratio", {"fix": {"k": 0, "l": 0}}, "found"),
    "asymmetric": ("ratio", {"fix": {"k": "3/2", "l": 1, "m": "0"}}, "excluded"),
    "source": (None, SOURCE, "conditional"),
    "free": ("source", {"fix": {"m": 0}}, "found"),
    "forced": ("source", {"fix": {"m": "2/3"}}, "excluded"),
    "first": ("source", {"additive": {"first": "p+q-2*m"}}, "found"),
    "discover": (None, LIGHT | {"degree": 2}, "found"),
    "quadratic": (
        None,
        LIGHT | {"additive": {"left": "s^2", "right": "t^2", "cross": "s*t"}},
        "found",
    ),
    "masked": (None, LIGHT | {"logarithmic": {"raw": "s", "mixed": "s*(s+t)*(s-t)"}}, "found"),
    "mixed": (
        None,
        LIGHT | {"additive": {"raw": "s^2"}, "logarithmic": {"ratio": "(s+t)/(s-t)"}},
        "found",
    ),
    "doppler": (None, BOOST | {"logarithmic": {"shift": "g", "boost": "b"}}, "found"),
    "constant": (None, LIGHT | {"additive": {"a": "s^2", "b": "s^2+1"}}, "found"),
    "ordinary": (None, BOOST | {"additive": {"shift": "g", "boost": "b"}}, "excluded"),
    "singular": (
        None,
        {"latent": ["z", "t"], "profiles": ["z+t", "(z+t)^2"], "additive": {"first": "z"}},
        "singular",
    ),
    "cancel": (
        None,
        {
            "latent": ["z", "t"],
            "profiles": ["z/t", "t"],
            "logarithmic": {"expr": "z*(z-t)/(t*(z-t))"},
        },
        "found",
    ),
}


def load(name):
    return tomllib.loads((EX / (name + ".toml")).read_text())


def recipe():
    steps = []
    for name, (prev, _, status) in CASES.items():
        op = f'observe = "{prev}"' if prev else 'run = "separate"'
        steps.append(
            f'[[steps]]\nname = "{name}"\n{op}\nfile = "../separate/{name}.toml"\n'
            f'[steps.expect]\nstatus = "{status}"\n'
        )
    return "\n".join(steps)


if __name__ == "__main__":
    write(EX, {n: r[1] for n, r in CASES.items()})
    FLOW.write_text(recipe())
