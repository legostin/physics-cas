"""Systematic tests of polynomial product rules, including unequal degrees."""

import tomllib
from pathlib import Path

from .inputs_toml import write

ROOT = Path(__file__).resolve().parents[1]
EX = ROOT / "examples/prolong"
FLOW = ROOT / "examples/workflow/prolong.toml"
OUT = ROOT / "reports/prolong"


def forms(r, s, order=2):
    a = ["a" + str(j) for j in range(r + 1)]
    b = ["b" + str(j) for j in range(s + 1)]
    outputs = {
        "p" + str(n): "+".join(
            l + "*" + t for i, l in enumerate(a) for j, t in enumerate(b) if i + j == n
        )
        for n in range(r + s + 1)
    }

    def pattern(c):
        return {v: (["u"] if i == 0 else ["v"] if i + 1 == len(c) else []) for i, v in enumerate(c)}

    return {
        "axes": ["u", "v"],
        "fields": pattern(a) | pattern(b),
        "outputs": outputs,
        "depends": pattern(outputs),
        "order": order,
        "guards": ["p0_u", "p" + str(r + s) + "_v"],
    }


MAXWELL = {
    "axes": ["u", "v"],
    "fields": {"a": ["u"], "b": [], "c": ["v"], "d": ["u"], "e": [], "f": ["v"]},
    "outputs": {"P": "a*d", "K": "a*e+b*d", "M": "a*f+4*b*e+c*d", "N": "b*f+c*e", "R": "c*f"},
    "depends": {"P": ["u"], "K": [], "M": [], "N": [], "R": ["v"]},
    "guards": ["P_u", "R_v"],
    "order": 1,
}
CASES = {
    "first": (None, MAXWELL, "found"),
    "mixed": ("first", {"order": 2}, "found"),
    "third": ("mixed", {"order": 3}, "found"),
    "combine": (
        "mixed",
        {"tests": {"A": "P+K", "B": "P-K", "C": "R+N+M", "D": "R", "E": "R+N-M"}},
        "found",
    ),
    "one": (None, forms(1, 1), "found"),
    "different": (None, forms(1, 2), "inconsistent"),
    "reverse": (None, forms(3, 2), "inconsistent"),
    "six": (None, forms(3, 3), "found"),
    "eight": (None, forms(4, 4), "found"),
    "contrast": (
        None,
        {
            "axes": ["t"],
            "fields": {"a": ["t"], "b": []},
            "outputs": {"X": "a^2/2", "Y": "a*b/3+1"},
            "depends": {"X": ["t"], "Y": []},
            "guards": ["X_t"],
            "order": 2,
        },
        "found",
    ),
    "cubic": (
        None,
        {
            "axes": ["t"],
            "fields": {"x": ["t"]},
            "outputs": {"F": "x^3", "G": "x"},
            "depends": {"F": [], "G": ["t"]},
            "guards": ["G_t"],
            "max_power": 6,
            "order": 3,
        },
        "inconsistent",
    ),
}


def load(name):
    return tomllib.loads((EX / (name + ".toml")).read_text())


def recipe():
    steps = []
    for name, (prev, _, status) in CASES.items():
        op = f'observe = "{prev}"' if prev else 'run = "prolong"'
        steps.append(
            f'[[steps]]\nname = "{name}"\n{op}\nfile = "../prolong/{name}.toml"\n'
            f'[steps.expect]\nstatus = "{status}"\n'
        )
    return "\n".join(steps)


if __name__ == "__main__":
    write(EX, {n: r[1] for n, r in CASES.items()})
    FLOW.write_text(recipe())
