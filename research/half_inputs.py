"""Calibrate a common parameter. Vary the rotations and the available features."""

import tomllib
from pathlib import Path

from .half_data import measure, samples
from .inputs_toml import write

ROOT = Path(__file__).resolve().parents[1]
EX = ROOT / "examples/half"
FLOW = ROOT / "examples/workflow/half.toml"
OUT = ROOT / "reports/half"
WIDTHS = {"wide": 9, "plain": 5, "square": 3}


def features(f, width):
    if width == 3:
        a, b, c, d, e = f[:5]
        return [a + b - 2 * c, d, e]
    return f[:width]


def data(rows, order, width):
    return {
        "features": [list(map(str, features(f, width))) for f, r in rows],
        "rhs": [list(map(str, r[order])) for f, r in rows],
    }


def models():
    cases = {
        "branches": (
            "paramfit",
            None,
            {"features": [[1, 0], [1, 1], [1, 2]], "rhs": [[1], [0, 0, 1], [7]]},
            "multiple",
        ),
        "choose": ("paramfit", "branches", {"features": [[1, 3]], "rhs": [[8, 1]]}, "unique"),
        "clash": ("paramfit", "choose", {"features": [[1, 4]], "rhs": [[14]]}, "impossible"),
        "below": ("copies", None, {"mode": "uniform", "error": "0.7071"}, "can_reject"),
        "exact": ("copies", "below", {"error_sq": "1/2"}, "always_compatible"),
        "above": ("copies", "exact", {"error": "0.70711"}, "always_compatible"),
    }
    observations = [measure(q, c) for q, c in samples()]
    for name, width in WIDTHS.items():
        train = observations if width == 9 else observations[:8]
        for order in range(1, 5):
            fits = order == 3 or (order == 4 and width > 3)
            status = ("free" if width == 9 else "unique") if fits else "impossible"
            cases[name + str(order)] = ("paramfit", None, data(train, order, width), status)
    return cases


def recipe(cases):
    steps = []
    for name, (kind, parent, _, status) in cases.items():
        op = f'run = "{kind}"' if parent is None else f'observe = "{parent}"'
        row = (
            f'[[steps]]\nname = "{name}"\n{op}\nfile = "../half/{name}.toml"\n'
            f'[steps.expect]\nstatus = "{status}"\n'
        )
        if name in {"wide3", "wide4"}:
            row += '"sparse.condition" = ["-1/2", "1"]\n'
        if name in {"plain3", "plain4", "square3"}:
            row += 'condition = ["-1/2", "1"]\n'
        steps.append(row)
    return "\n".join(steps)


def load(name):
    return tomllib.loads((EX / (name + ".toml")).read_text())


if __name__ == "__main__":
    cases = models()
    write(EX, {name: x[2] for name, x in cases.items()})
    FLOW.write_text(recipe(cases))
