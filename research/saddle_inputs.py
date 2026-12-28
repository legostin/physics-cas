"""Half-period images in a finite control and two signs of the sector model."""

import tomllib
from copy import deepcopy

from .evolve_inputs import request
from .inputs_toml import write
from .segment_inputs import ROOT, line
from .segment_inputs import recipe as previous
from .virial_inputs import base, readings

FLOW = ROOT / "examples/workflow/saddle.toml"
EX = ROOT / "examples/saddle"
OUT = ROOT / "reports/saddle"

CASES = {
    "first": ("main", "same"),
    "small": ("light", "same"),
    "highMinus": ("heavy", "same"),
    "highPlus": ("twin", "same"),
    "centers": ("heavy", "centroid"),
    "narrow": ("heavy", "same"),
    "lower": ("states64", "same"),
    "upper": ("states65", "same"),
}

# Calibrate the fast mode as in 084, preserve the initial slow velocity.
SCALES = {
    "64": (6400000000, "0.000006653194915301181", "-11922.5050334221"),
    "65": (6500000000, "0.000006584780842556424", "-12046.3766012261"),
}


def demo():
    return {
        "source": {
            "source": {
                "potential": {
                    "finite": {
                        "modes": [[2, 0, "1/4"], [0, 2, "1/4000000000"]],
                        "budget": 2,
                        "radius_sq": 1000000,
                    }
                },
                "initial": {"reference": 0, "p": [10, 0], "q": [1, 0]},
                "horizon": 3,
                "padding": "1/100",
            },
            "line": {"p": [1, 0]},
            "range": ["-1/10", "1/10"],
        },
        "data": {"contrasts": [[-2, 0, 0, -1, "c"], [0, 0, 9, 1, "c"], [2, 0, 0, -1, "c"]]},
        "charges": [["1/2", 0, 1, 0]],
        "D": 1,
        "response": 1,
        "padding": "1/100",
        "exposure": "same",
    }


def controls():
    exact = demo()
    imperfect = deepcopy(exact)
    imperfect["source"]["source"]["potential"]["finite"]["modes"].append([0, 1, "1/100000000"])
    blocked = deepcopy(exact)
    blocked["source"]["source"]["potential"]["finite"]["modes"].append([0, 1, "1/1000000"])
    detached = deepcopy(blocked)
    blocked["source"]["source"]["potential"]["finite"]["modes"].append([1, 0, "1/1000000"])
    return {"exact": exact, "broken": imperfect, "detached": detached, "blocked": blocked}


def variant():
    s = request("high")
    s["sector"] |= {"D": 5, "scheme": [5, 2, 2]}
    return s


def transfer(key):
    z = base()
    z.pop("D")
    z["exposure"] = CASES[key][1]
    return z | {"padding": "1/1000" if key == "narrow" else "1/200"}


def inputs():
    d = controls() | {"flipped": variant(), "twin": line("high")}
    for k, (h, x, v) in SCALES.items():
        t = request("high")
        t["sector"] |= {"height_ev": h, "scale": x}
        t["initial"]["p"] = [t["initial"]["p"][0], v]
        d["trial" + k] = t
        d["states" + k] = {"line": {"p": [0, v]}, "range": ["-3/100", "-7/250"], "horizon": 3600}
    return d | {k: transfer(k) for k in CASES} | readings()


def load(key):
    return tomllib.loads((EX / f"{key}.toml").read_text())


def recipe():
    steps = []

    def add(k, op, src, expect, via=None, file=None):
        s = f'[[steps]]\nname = "{k}"\n{op} = "{src}"\n'
        if via:
            s += f'via = "{via}"\n'
        path = file or "saddle/" + k
        steps.append(s + f'file = "../{path}.toml"\n[steps.expect]\nstatus = "{expect}"\n')

    for k in controls():
        add(k, "run", "saddle", "unresolved" if k == "blocked" else "ambiguous")
    wanted = {
        "seed",
        "srcfull",
        "srcother",
        "minus",
        "plus",
        "base",
        "high",
        "low",
        "baseClocks",
        "lowClocks",
        "highClocks",
        "main",
        "heavy",
        "light",
    }
    for block in previous().split("[[steps]]")[1:]:
        if tomllib.loads(block)["name"] in wanted:
            steps.append("[[steps]]" + block.rstrip() + "\n")
    add("flipped", "export", "plus", "bounded", "evolve")
    add("twinClocks", "observe", "flipped", "compatible", file="evolve/reflected")
    add("twin", "export", "twinClocks", "covered", "segment")
    for k in SCALES:
        add("trial" + k, "export", "minus", "bounded", "evolve")
        add("clocks" + k, "observe", "trial" + k, "compatible", file="evolve/direct")
        add("states" + k, "export", "clocks" + k, "covered", "segment")
    for k, (name, _) in CASES.items():
        add(
            k,
            "export",
            name,
            "ambiguous" if k in ("highMinus", "highPlus", "centers", "upper") else "unresolved",
            "saddle",
        )
    for k, expect in (("signed", "pruned"), ("tight", "both_excluded"), ("loose", "unresolved")):
        add(k, "observe", "highMinus", expect)
    return "\n".join(steps)


if __name__ == "__main__":
    write(EX, inputs())
    FLOW.write_text(recipe())
