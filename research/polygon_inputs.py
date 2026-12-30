"""Compare polygon protection with symmetry-breaking paired responses."""

import tomllib

from . import tension_inputs
from .budget_inputs import ROOT
from .inputs_toml import write

EX = ROOT / "examples/polygon"
OUT = ROOT / "reports/polygon"
FLOW = ROOT / "examples/workflow/polygon.toml"


def request():
    return {"scale": "1/200", "masks": [], "degree": 24, "coupling": "inherit"}


def demo():
    return request() | {
        "scheme": [10, 1, 4],
        "coupling": ["-7", "-5"],
        "masks": [[0, 2, 4, 5, 6, 8], [0, 1, 2, 3, 4, 6, 7, 8, 9]],
    }


def exports():
    return {"poly" + k[4:]: (k, request(), "mixed") for k in tension_inputs.exports()}


def updates():
    off = {"coupling": [0, 0]}
    return {
        "alone": ("demo", off, "protected"),
        "reverse": ("demo", {"coupling": [5, 7]}, "mixed"),
        "boundary": ("demo", {"coupling": [-1, -1]}, "mixed"),
        "fraction": ("demo", {"coupling": ["-9/10", "-1/2"]}, "mixed"),
        "uncertain": ("demo", {"coupling": ["-1", "-9/10"]}, "open"),
        "broad": ("demo", {"scale": "1/2"}, "mixed"),
        "pair": ("alone", {"masks": [[0, 5]]}, "broken"),
        "missed": ("alone", {"masks": [[0, 1, 3, 7, 9]]}, "broken"),
        "partial": ("alone", {"masks": [[0, 2]]}, "protected"),
        "three": ("demo", {"scheme": [6, 1, 2], "masks": [[0, 2, 3, 4]]}, "mixed"),
        "seven": ("demo", {"scheme": [14, 1, 6], "masks": [[0, 2, 4, 6, 7, 8, 10, 12]]}, "mixed"),
        "nine": ("alone", {"scheme": [18, 1, 8], "masks": [[0, 6, 9, 12]]}, "protected"),
        "composite": ("nine", {"masks": [[3, 5, 16, 17]]}, "broken"),
        "outside": ("alone", {"scheme": [8, 1, 3], "masks": [[0]]}, "outside"),
    }


def inputs():
    return {"demo": demo()} | {k: t for k, (_, t, _) in (exports() | updates()).items()}


def recipe():
    blocks = tension_inputs.recipe().split("[[steps]]")[1:]
    include = {u for u, _, _ in exports().values()}
    for body in reversed(blocks):
        z = tomllib.loads(body)
        if z["name"] in include:
            include.update(z[t] for t in ("export", "observe") if t in z)
    steps = ["[[steps]]" + b.rstrip() + "\n" for b in blocks if tomllib.loads(b)["name"] in include]

    def add(name, op, src, status, via=None):
        h = f'[[steps]]\nname = "{name}"\n{op} = "{src}"\n'
        if via:
            h += f'via = "{via}"\n'
        steps.append(h + f'file = "../polygon/{name}.toml"\n[steps.expect]\nstatus = "{status}"\n')

    add("demo", "run", "polygon", "mixed")
    for k, (u, _, s) in exports().items():
        add(k, "export", u, s, "polygon")
    for k, (u, _, s) in updates().items():
        add(k, "observe", u, s)
    return "\n".join(steps)


def load(key):
    return tomllib.loads((EX / f"{key}.toml").read_text())


if __name__ == "__main__":
    write(EX, inputs())
    FLOW.write_text(recipe())
