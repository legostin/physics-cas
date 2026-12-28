"""Candidates from 083 and controls for two exact log-radius responses."""

import tomllib
from fractions import Fraction as Q

from .evolve_inputs import request
from .inputs_toml import write
from .vacuum_inputs import ROOT, SCAN
from .vacuum_inputs import recipe as prior

OUT = ROOT / "reports/torus"
EX = ROOT / "examples/torus"
FLOW = ROOT / "examples/workflow/torus.toml"
GROUPS = {
    False: [[10, 1, 4], [10, 1, 6]],
    True: [[5, 2, 2], [5, 2, 3]],
}


def candidate(scheme):
    return {
        "mass": "momentum",
        "include": True,
        "winding": 2,
        "extra": 5,
        "scale_sq": "1/40000",
        "scheme": scheme,
    }


def example(scheme=None):
    return candidate(scheme or [10, 1, 4]) | {"signs": {"Y": 1, "L": 1, "C": -1}}


def controls():
    return {
        "demo": (example(), "embedded"),
        "common": (example() | {"mass": "volume"}, "common"),
        "eight": (example([8, 1, 3]), "gauge"),
        "odd": (example([4, 3, 1]), "gauge"),
        "coprime": (example([3, 5, 0]), "gauge"),
        "shared": (example([4, 2, 2]) | {"extra": 8}, "embedded"),
        "first": (example() | {"winding": 1, "extra": 10}, "embedded"),
        "none": (example() | {"extra": 0, "scale_sq": "4/5"}, "embedded"),
    }


def exports():
    return {
        f"{k}{j}": (k, candidate(g))
        for k, target in SCAN.items()
        for j, g in enumerate(GROUPS[target in ("other", "last")])
    }


def update():
    return {
        "four": ("demo", {"extra": 4}, "dimension"),
        "short": ("demo", {"winding": 1}, "unresolved"),
        "loose": ("demo", {"include": False}, "embedded"),
        "over": ("demo", {"scale_sq": "81/100"}, "excess"),
        "heavy": (
            "scan0",
            {"scale_sq": str(Q(request("high")["sector"]["scale"]) ** 2)},
            "embedded",
        ),
        "base": (
            "scan0",
            {"scale_sq": str(Q(request("base")["sector"]["scale"]) ** 2)},
            "embedded",
        ),
    }


def inputs():
    return (
        {k: r for k, (r, _) in controls().items()}
        | {k: r for k, (_, r) in exports().items()}
        | {k: r for k, (_, r, _) in update().items()}
    )


def recipe():
    steps = []

    def add(k, op, src, status, via=""):
        head = f'[[steps]]\nname = "{k}"\n{op} = "{src}"\n'
        if via:
            head += f'via = "{via}"\n'
        steps.append(head + f'file = "../torus/{k}.toml"\n[steps.expect]\nstatus = "{status}"\n')

    for k, (_, status) in controls().items():
        add(k, "run", "torus", status)
    include = {"seed", *("src" + t for t in SCAN.values()), *SCAN}
    for block in prior().split("[[steps]]")[1:]:
        if tomllib.loads(block)["name"] in include:
            steps.append("[[steps]]" + block.rstrip() + "\n")
    for k, (u, _) in exports().items():
        add(k, "export", u, "embedded", "torus")
    for k, (u, _, status) in update().items():
        add(k, "observe", u, status)
    return "\n".join(steps)


def load(key):
    return tomllib.loads((EX / f"{key}.toml").read_text())


if __name__ == "__main__":
    write(EX, inputs())
    FLOW.write_text(recipe())
