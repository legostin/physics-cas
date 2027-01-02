"""Synthetic readouts, boundary controls and nonuniform schedules."""

import tomllib
from fractions import Fraction as Q
from pathlib import Path

from .inputs_toml import write

ROOT = Path(__file__).resolve().parents[1]
EX = ROOT / "examples/crossing"
FLOW = ROOT / "examples/workflow/crossing.toml"
OUT = ROOT / "reports/crossing"


def cartesian(u, v):
    """Static square plus -u² X⁴ and +v² Y⁴."""
    p, q = 1 - u**2, 4 + v**2
    return {
        "u": u,
        "v": v,
        "electric": [
            [str(p + q + Q(4, 3)), 0, 0],
            [0, str(-p - q + Q(4, 3)), 0],
            [0, 0, "-8/3"],
        ],
        "magnetic": [[0, p - q, 0], [p - q, 0, 0], [0, 0, 0]],
    }


def read(*entries):
    return {"readings": list(entries)}


def schedule(d, e, *points):
    return {"mode": "schedule", "degrees": [d, e], "probes": list(points)}


CASES = {
    "start": (None, read({"u": 0, "v": 0, "plus": 1, "minus": 2}), "motion_open"),
    "predict": ("start", read({"u": 1, "v": 1, "plus": 5, "minus": -1}), "forecast"),
    "open": ("predict", read({"xz": {"im": ["3/4", "5/4"]}}), "excluded"),
    "margin": ("open", {"slack": "0.749999999999999999999"}, "excluded"),
    "touch": ("open", {"slack": "3/4"}, "forecast"),
    "stop": ("open", {"slack": "3/2"}, "motion_open"),
    "null": ("predict", read({"xz": 0, "yz": 0, "zz": 0}), "zero_allowed"),
    "retry": ("open", read({"u": 0, "plus": 2}), "inconsistent"),
    "repair": ("retry", {"slack": "1/2"}, "excluded"),
    "overlap": ("retry", {"slack": "3/4"}, "forecast"),
    "fixed": (None, read(cartesian(0, 0)), "motion_open"),
    "front": ("fixed", read(cartesian(1, 0)), "motion_open"),
    "cross": ("front", read(cartesian(0, 1)), "excluded"),
    "edge": ("cross", {"slack": "1/2"}, "motion_open"),
    "oblique": (
        None,
        read(
            {"u": "2/7", "v": -1, "plus": [1, [-3, -2]], "minus": {"re": [-1, 0]}},
            {"u": 7, "v": 0, "plus": [1, [1, 2]], "minus": {"re": [3, 5]}, "yz": [2, -3]},
        ),
        "excluded",
    ),
    "partial": (
        None,
        schedule(1, 4, {"u": 0, "v": 0, "order": 1}, {"u": 1, "v": "1/2"}),
        "insufficient",
    ),
    "gap": ("partial", {"probes": [{"v": 1}]}, "insufficient"),
    "repeat": ("gap", {"probes": [{"v": "1.0"}]}, "insufficient"),
    "finish": ("gap", {"probes": [{"v": 1, "order": 1}]}, "determining"),
    "both": (None, schedule(5, 8, {"u": 1, "v": 0}, {"u": -1, "v": 1}), "insufficient"),
    "full": ("both", {"probes": [{"u": 0, "order": 3}, {"v": 2, "order": 6}]}, "determining"),
}


def load(name):
    return tomllib.loads((EX / (name + ".toml")).read_text())


def recipe():
    steps = []
    for name, (prev, _, status) in CASES.items():
        op = f'observe = "{prev}"' if prev else 'run = "crossing"'
        steps.append(
            f'[[steps]]\nname = "{name}"\n{op}\nfile = "../crossing/{name}.toml"\n'
            f'[steps.expect]\nstatus = "{status}"\n'
        )
    return "\n".join(steps)


if __name__ == "__main__":
    write(EX, {n: r[1] for n, r in CASES.items()})
    FLOW.write_text(recipe())
