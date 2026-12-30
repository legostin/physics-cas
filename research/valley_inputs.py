"""Polynomial synthesis, missing phases, and five fixed-volume profiles."""

import tomllib

from .budget_inputs import ROOT
from .inputs_toml import write

EX = ROOT / "examples/valley"
OUT = ROOT / "reports/valley"
FLOW = ROOT / "examples/workflow/valley.toml"

S = [1, 0, 1, 1, 10, 1, 4, 1, -1]
A = [1, 0, 2, 2, 5, 2, 3, -1, -1]
B = [1, 0, 2, 2, 10, 1, 4, 1, -1]
C = [1, 1, 1, 2, 4, 5, 1, -1]
D = [1, 1, 2, 2, 4, 5, 1, -1]

MATRIX = [
    [-1, 0, 0, -1],
    [-1, -1, 0, 0],
    [0, -1, -1, 0],
    [0, 0, -1, 1],
    [2, 0, 0, 0],
    [0, 2, 0, 0],
    [0, 0, 2, 0],
    [0, 0, 0, 2],
]


def request(v=None, d=6):
    data = {"degree": d, "direction": [1, 1]}
    if v:
        data["pick"] = v
    return data


def orbit(waves, radii, degree, speed, probe=None):
    s = {"mode": "orbit", "waves": waves, "radii_sq": radii, "degree": degree, "direction": speed}
    if probe is not None:
        s["probe"] = probe
    return s


def cases():
    return {
        "demo": (orbit([[1, 0], [0, 1], [1, 1], [-1, 2]], [1, 2, 3, 4], 4, [2, -1]), "built"),
        "index": (orbit(MATRIX, [1] * 8, 4, [1, 2, 0, -1], [[-1, 0]] + [[1, 0]] * 7), "copies"),
        "cover": (orbit([[2], [12]], ["1/2", "3/4"], 4, [1]), "flat"),
        "free": (orbit([[2, 0], [0, -3]], [1, 2], 4, [0, 1]), "built"),
        "signed": (
            orbit([[2], [-2], [2]], [1, 1, 1], 4, ["2/3"], [[0, 1], [0, -1], [0, 1]]),
            "built",
        ),
        "long": (orbit([[1], [15]], ["1/8", 2], 16, [1]), "built"),
        "denom": (
            orbit([[2, 0], [0, 3], [1, 1], [1, -1]], [2, "2/3", "1/3", 7], 8, [1, -1]),
            "built",
        ),
        "edge": (orbit([[1], [64]], [3, 4], 16, [-1]), "flat"),
        "none": (
            {"mode": "catalogue", "scheme": [10, 1, 4], "extra": 5, "winding": 1, "scale": "1/200"}
            | request(),
            "empty",
        ),
    }


def exports():
    return {
        name: ("search", request(p), "built")
        for name, p in (
            ("all", None),
            ("single", S),
            ("duala", A),
            ("dualb", B),
            ("square", C),
            ("double", D),
        )
    }


def updates():
    return {
        "gap": ("index", {"degree": 6}, "built"),
        "even": ("cover", {"degree": 8}, "built"),
        "shallow": ("long", {"degree": 14}, "flat"),
        "test": (
            "demo",
            {"probe": [["3/5", "4/5"], [1, 0], ["3/5", "4/5"], ["3/5", "-4/5"]]},
            "built",
        ),
        "off": ("demo", {"probe": [[1, 0], [1, 0], [2, 0], [0, 1]]}, "built"),
        "blind": ("square", {"degree": 4}, "flat"),
        "blindtwo": ("double", {"degree": 4}, "flat"),
        "slow": ("single", {"direction": ["1/10", "1/10"]}, "built"),
        "small": ("dualb", {"scale": "1/10000"}, "built"),
    }


def inputs():
    return {k: a for k, (a, _) in cases().items()} | {
        k: t for k, (_, t, _) in (exports() | updates()).items()
    }


def recipe():
    steps = []

    def add(name, op, src, status, via=None, folder="valley"):
        h = f'[[steps]]\nname = "{name}"\n{op} = "{src}"\n'
        if via:
            h += f'via = "{via}"\n'
        steps.append(
            h
            + f'file = "../{folder}/{("demo" if name == "search" else name)}.toml"\n[steps.expect]\nstatus = "{status}"\n'
        )

    add("search", "run", "twins", "resolved", folder="twins")
    for k, (_, s) in cases().items():
        add(k, "run", "valley", s)
    for k, (u, _, s) in exports().items():
        add(k, "export", u, s, "valley")
    for k, (u, _, s) in updates().items():
        add(k, "observe", u, s)
    return "\n".join(steps)


def load(key):
    return tomllib.loads((EX / f"{key}.toml").read_text())


if __name__ == "__main__":
    write(EX, inputs())
    FLOW.write_text(recipe())
