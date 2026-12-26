"""Paired radii, the same matching as in 069 and independent variations."""

import argparse
from fractions import Fraction as Q
from itertools import combinations
from pathlib import Path

from .calibrate_inputs import materials
from .campaign_inputs import write
from .orbit_inputs import sources
from .origin_inputs import geometric, matter


def physics():
    g = geometric()
    m = materials()
    bodies = {k: matter(v) for k, v in m.items()}
    bodies["Earth"] = g["bodies"]["Earth"]
    effect = {k: {"qcd": str(-r["term"])} for k, r in m.items()}
    effect["Earth"] = {"qcd": str(-10 * Q(sources()["Earth"]["effect"]["nuclear"]))}
    return {
        "sizes": [1, 2, 3],
        "sectors": g["sectors"],
        "source": "Earth",
        "variation": "alpha",
        "slopes": g["slopes"],
        "bodies": bodies,
        "pairs": {i + "_" + j: [i, j] for i, j in combinations(m, 2)},
        "parameters": {
            "strong": {"range": [-1, 1], "slopes": {"qcd": "-color"}},
            "angle": {"range": ["-0.01", "0.01"], "slopes": {"alpha": "hyper-weak"}},
            "nuclear": {"range": ["-0.1", "0.1"], "bodies": effect},
        },
    }


def toy():
    return {
        "sizes": [1],
        "sectors": ["field"],
        "source": "Source",
        "variation": "strength",
        "slopes": {"strength": "-field"},
        "bodies": {"Source": {}, "A": {"strength": 1}, "B": {}},
        "pairs": {"contrast": ["A", "B"]},
    }


def inputs():
    model = physics()
    stress = model | {"sizes": [1, 2, 3, 4]}
    blind = {"sizes": [6], "rules": [0, 1], "select": ["p6_n10_n10_n10_1"]}
    return {
        "toy": toy(),
        "survey": model,
        "four": stress,
        "probe": {"opened": {"minimum": 10000, "limits": {"Be_Rh": 60}}},
        "alloy": {"opened": {"minimum": 10000, "limits": {"TA6V_PtRh": 0}}},
        "falsify": {"opened": {"minimum": 10000, "limits": {"Be_V": 10}}},
        "tuned": model | {"sizes": [4], "select": ["p4_6_19_13_1"]},
        "earth": model | blind,
        "both": two_sources() | blind,
        "null": {"opened": {"minimum": 1, "limits": {"V_Ti": 0}}},
    }


def two_sources():
    model = physics()
    model["bodies"]["Sun"] = geometric()["bodies"]["Sun"]
    model["parameters"]["nuclear"]["bodies"]["Sun"] = {
        "qcd": str(-10 * Q(sources()["Sun"]["effect"]["nuclear"]))
    }
    return model | {"source": ["Sun", "Earth"]}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", type=Path, required=True)
    folder = parser.parse_args().write
    folder.mkdir(parents=True, exist_ok=True)
    write(folder, inputs)
