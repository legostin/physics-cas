"""Study 077. Retrospective amplitude and curvature tests, including the four profiles from 074."""

import tomllib
from fractions import Fraction as Q

from .budget_inputs import RESPONSE, ROOT, UNIT
from .holdout_inputs import observations
from .reciprocity_inputs import geometry

FLOW = ROOT / "examples/workflow/hierarchy.toml"
# multiplier, data combination, calibration diameter, failures, changes to the spectrum.
CASES = {
    "old": (2, "old", 0, 0, {}),
    "standard": (2, "both", 0, 0, {}),
    "pooled": (2, "pooled", 0, 2, {}),
    "missing": (2, "both", 0, 2, {}),
    "free": (2, "both", "free", 0, {}),
    "ten": (2, "both", 10, 0, {}),
    "twelve": (2, "both", 12, 0, {}),
    "plus": (2, "three", 0, 0, {}),
    "loose": (3, "both", 0, 0, {}),
    "slight": ("201/100", "both", 0, 0, {}),
    "before": ("2.00748", "both", 0, 0, {}),
    "after": ("2.00749", "both", 0, 0, {}),
    "keep": ("2.01196", "both", "free", 0, {}),
    "lose": ("2.01197", "both", "free", 0, {}),
    "tight": ("9/5", "both", 0, 2, {}),
    "band": (2, "both", 0, 0, {"spread": "107/100"}),
    "wider": (2, "both", 0, 0, {"spread": "108/100"}),
    "leak": (2, "both", 0, 0, {"leak": "1/500"}),
    "broken": (2, "both", 0, 0, {"leak": "3/1000"}),
}


def limits():
    return {"gain": str(UNIT * RESPONSE), "fraction": "1/100", "period": 6000}


def readings(data, k, series):
    ptb = observations()["ptb"]["series"]
    a = {
        f"r{i:03d}": [str(l - Q(1, 20)), str(h + Q(1, 20)), str(y), str(w)]
        for i, (_, y, w, l, h) in enumerate(data)
    }
    b = ptb["PTB_E3_Sr4"]
    groups = {"Sr1": a}
    if series == "pooled":
        groups = {"all": a | {"s" + name: v for name, v in b.items()}}
    if series in ("both", "three"):
        groups["Sr4"] = b
    if series == "three":
        groups["Srnew"] = ptb["PTB_E3_Sr3_new"]
    return {"multiplier": k, "series": groups}


def raw(rows):
    return {
        key: {
            "data": readings(rows, k, group),
            "jump": jump,
            "losses": loss,
            "frontier": key in ("standard", "plus"),
            "geometry": geometry(),
            "law": limits() | change,
        }
        for key, (k, group, jump, loss, change) in CASES.items()
    }


def local():
    # Three measurements of a shifted affine signal with and without a known sensor jump.
    z = {
        "data": {
            "series": {
                "north": {"start": [0, 0, 4, 1], "end": [2, 2, 8, 1]},
                "south": {"peak": [1, 1, 16, 1]},
            },
            "multiplier": 0,
        },
        "jump": 0,
    }
    return {
        "toy": z,
        "weak": {"law": {"gain": 1, "fraction": 1, "period": 10}},
        "shift": z | {"jump": 10, "law": {"gain": 1, "fraction": 1, "period": 10}},
        "later": {"jump": 0, "law": limits()},
    }


def archived():
    return local() | {
        k: tomllib.loads((ROOT / f"examples/hierarchy/{k}.toml").read_text()) for k in CASES
    }
