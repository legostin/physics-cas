"""Continuous initial-velocity tests and measurement designs for study 085."""

import tomllib
from fractions import Fraction as Q

from .anchor_controls import coefficients
from .anchor_inputs import day
from .evolve_inputs import ROOT, local
from .evolve_inputs import load as trial
from .evolve_inputs import recipe as previous
from .inputs_toml import write

OUT = ROOT / "reports/segment"
EX = ROOT / "examples/segment"
FLOW = ROOT / "examples/workflow/segment.toml"
MODELS = {"main": "base", "light": "low", "mirror": "flip", "heavy": "high"}
TRIPLE = ["2027-10-23", "2027-11-24", "2027-12-26"]
# Second member, calendar, instruments, gravity background and relative halfwidth.
CASES = {
    "first": ("light", 0, "c", "zero", 1),
    "twins": ("mirror", 0, "c", "zero", 1),
    "sign": ("mirror", 0, "both", "line", 1),
    "year": ("light", 2027, "c", "zero", 1),
    "gravity": ("light", 2027, "g", "zero", 1),
    "pair": ("light", 2027, "both", "zero", 1),
    "later": ("light", 2035, "c", "zero", 1),
    "blind": ("mirror", 2027, "c", "zero", 1),
    "absolute": ("mirror", 2027, "g", "zero", 1),
    "joint": ("mirror", 2027, "both", "zero", 1),
    "drift": ("mirror", 2027, "both", "line", 1),
    "noisy": ("mirror", 2027, "both", "zero", 100),
    "close": ("heavy", 2027, "c", "zero", 1),
}


def line(key):
    return {
        "line": {"p": [0, trial(key)["initial"]["p"][1]]},
        "range": ["-11/100", "1/100"] if key == "low" else ["-3/100", "4/25"],
        "horizon": 6500,
    }


def calendar(year, channels, bg, cost):
    clock = {"kind": "clock", "radius": "1/2", "weight": 1, "background": "line"}
    force = {
        "kind": "gravity",
        "charges": list(map(str, list(coefficients())[-1])),
        "radius": "1/2",
        "weight": cost,
        "background": bg,
    }
    d = {}
    if channels in ("c", "both"):
        d["clock"] = clock
    if channels in ("g", "both"):
        d["fall"] = force
    first = day("2027-02-01")
    dates = (
        {"first": str(first + Q(1, 2)), "step": 1, "count": day(f"{year + 1}-01-01") - first}
        if year
        else {"times": [str(day(k) + Q(1, 2)) for k in TRIPLE]}
    )
    return dates | {"instruments": d, "resolution": 12}


def examples():
    toy = {"source": local()["toy"], "line": {"q": [0, "1/20"]}, "range": [-1, 1]}
    other = {"source": local()["toy"], "line": {"q": [0, -2]}, "range": ["19/20", "21/20"]}
    small = {
        "first": -3,
        "step": "1/2",
        "count": 13,
        "resolution": 4,
        "instruments": {
            "clock": {"kind": "clock", "background": "line", "weight": 1, "radius": "1/10"}
        },
    }
    return {"toy": toy, "other": other, "loose": toy | {"range": [0, 10]}, "demo": small}


def inputs():
    return (
        examples()
        | {k: line(i) for k, i in MODELS.items()}
        | {k: calendar(*data[1:]) for k, data in CASES.items()}
    )


def load(key):
    return tomllib.loads((EX / f"{key}.toml").read_text())


def recipe():
    steps = []

    def add(key, op, src, status):
        name = f'"{src}"' if isinstance(src, str) else str(src)
        header = f'[[steps]]\nname = "{key}"\n{op} = {name}\n'
        if op != "run":
            header += 'via = "segment"\n'
        steps.append(
            header + f'file = "../segment/{key}.toml"\n[steps.expect]\nstatus = "{status}"\n'
        )

    for k in ("toy", "other", "loose"):
        add(k, "run", "segment", "unresolved" if k == "loose" else "covered")
    add("demo", "join", ["toy", "other"], "separated")
    include = {
        "seed",
        "srcfull",
        "srcother",
        "minus",
        "plus",
        *MODELS.values(),
        *(v + "Clocks" for v in MODELS.values()),
    }
    for block in previous().split("[[steps]]")[1:]:
        if tomllib.loads(block)["name"] in include:
            steps.append("[[steps]]" + block.rstrip() + "\n")
    for k, v in MODELS.items():
        add(k, "export", v + "Clocks", "covered")
    for k, v in CASES.items():
        status = (
            "alias"
            if k in ("first", "twins")
            else "unresolved"
            if k in ("blind", "close")
            else "separated"
        )
        add(k, "join", ["main", v[0]], status)
    return "\n".join(steps)


if __name__ == "__main__":
    write(EX, inputs())
    FLOW.write_text(recipe())
