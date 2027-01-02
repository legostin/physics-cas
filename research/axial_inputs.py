"""Conservation constraints for axial waves and exact compatibility controls."""

import tomllib
from pathlib import Path

from .inputs_toml import write

ROOT = Path(__file__).resolve().parents[1]
EX = ROOT / "examples/trace"
FLOW = ROOT / "examples/workflow/trace.toml"
OUT = ROOT / "reports/axial"

WAVE = {
    "phase": "k",
    "hidden": ["x", "y", "z", "d", "a"],
    "speed": "k*(k+2)/2",
    "growth": "1",
    "guard": "k",
    "power": 2,
    "flux": "a+d",
    "observable": "x+2*y+z",
    "equations": {
        "a": "(1-k)*(a^2-z)-a",
        "b": "(2*(1-k)*a-1)*x-(2*(1-k)*d-k^2)*y",
        "c": "(2*(1-k)*a-1)*y-(2*(1-k)*d-k^2)*z",
        "d": "(1-k)*(x-d^2)+k*k*d+k*k*(1+k)/4",
        "e": "(4*a-4*d-k)*(d+k*a)-4*(y+k*z-x-k*y)",
        "f": "x*z-y^2",
    },
    "degree": 4,
}
LOCKED = {
    "phase": "k",
    "hidden": ["x"],
    "speed": "2*k",
    "growth": "-1",
    "flux": "x",
    "observable": "x",
    "equations": {"profile": "x^2-k"},
}
CASES = {
    "pilot": (None, WAVE | {"degree": 3}, "unresolved"),
    "wave": (None, WAVE, "excluded"),
    "node": ("wave", {"guard": "1"}, "exceptional"),
    "locked": (None, LOCKED, "open"),
    "shift": ("locked", {"growth": "1"}, "exceptional"),
    "nonzero": ("shift", {"guard": "k"}, "excluded"),
    "polynomial": (
        "locked",
        {"equations": {"profile": "x^3-k"}, "speed": "3*k", "order": 3},
        "open",
    ),
    "pure": ("locked", {"equations": {"profile": "k^2+1"}}, "excluded"),
    "stall": ("locked", {"equations": {"profile": "k*(1+k^2)"}}, "exceptional"),
    "mixed": (
        "locked",
        {"equations": {"profile": "(x-1)*x"}, "speed": "0", "growth": "1"},
        "restricted",
    ),
    "repeated": ("mixed", {"equations": {"profile": "((x-1)*x)^2"}, "order": 4}, "restricted"),
    "neutral": ("mixed", {"growth": "0"}, "open"),
    "conditional": ("mixed", {"equations": {"profile": "k*(x-1)*x"}}, "restricted"),
    "zero": (
        "locked",
        {"equations": {}, "flux": "0", "observable": "k", "growth": "1", "guard": "k"},
        "excluded",
    ),
    "silent": ("zero", {"observable": "0"}, "open"),
    "unbound": ("locked", {"equations": {}}, "unresolved"),
    "cubic": (
        "locked",
        {
            "equations": {"profile": "x^3-k"},
            "growth": "1/2",
            "order": 3,
            "speed": "(k*k+2)/3",
            "guard": "k*(2*k*k+9*k+4)",
        },
        "excluded",
    ),
    "balanced": (
        None,
        LOCKED
        | {"speed": "2*k*(1-k)", "growth": "k-1", "flux": "x+x^2", "guard": "k*(1-k)", "power": 2},
        "open",
    ),
    "mismatch": ("balanced", {"growth": "1-k"}, "excluded"),
    "refit": ("balanced", {"growth": "k+1"}, "excluded"),
    "broken": (
        None,
        LOCKED | {"speed": "0", "growth": "1", "observable": "k", "equations": {"linear": "k*x-1"}},
        "exceptional",
    ),
    "weak": (
        None,
        LOCKED | {"speed": "0", "growth": "1", "equations": {"raw": "(k-1)*(x^2-1)"}},
        "exceptional",
    ),
}


def load(name):
    return tomllib.loads((EX / (name + ".toml")).read_text())


def recipe():
    steps = []
    for name, (prev, _, status) in CASES.items():
        op = f'observe = "{prev}"' if prev else 'run = "trace"'
        steps.append(
            f'[[steps]]\nname = "{name}"\n{op}\nfile = "../trace/{name}.toml"\n'
            f'[steps.expect]\nstatus = "{status}"\n'
        )
    return "\n".join(steps)


if __name__ == "__main__":
    write(EX, {n: r[1] for n, r in CASES.items()})
    FLOW.write_text(recipe())
