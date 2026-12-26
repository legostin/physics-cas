"""Study 071. Public summary inputs and deterministic choices for the optical clock test."""

import tomllib
from fractions import Fraction as Q

from .coherence_inputs import ROOT

PERIODS = (100, 200, 400, 800, 1600)
SUPPORT = ("loss", "reserve", "rest")
CASES = {
    **{
        ("line" if drift else "flat") + str(p): {"period": p, "drift": drift}
        for p in PERIODS
        for drift in (False, True)
    },
    "swapped": {"period": 400, "drift": True, "swap": True},
    "short": {"period": 400, "drift": True, "short": True},
    "wide": {"period": 400, "drift": True, "multiple": 5},
    "point": {"period": 400, "drift": True, "point": True},
}
# Local monochromatic reference amplitude from Hees et al., eq. 28.
# The clock signal period is half the period of the scalar field.
PLANCK_EV_S = Q("6.62607015e-34") / Q("1.602176634e-19")
GAIN = 10**18 * (Q("7e-31") * 86400 / PLANCK_EV_S) ** 2
RESPONSE = Q("1.4959916185449") * Q("6.01")


def local():
    model = {"gain": str(GAIN), "fractions": [1, "1/10", "1/100"], "predict": "qcd"}
    return {
        "toy": {"period": 4, "precision": 16, "readings": [[i, 0, 1] for i in range(4)]},
        "low": {"amplitude": "7/5"},
        "high": {"amplitude": "3/2"},
        "trial": {"amplitude": "9"},
        "field": model,
        "coupled": model | {"leakage": ["-1/1000", "1/1000"]},
    }


def archived():
    return local() | {
        k: tomllib.loads((ROOT / f"examples/tone/{k}.toml").read_text()) for k in (*CASES, *SUPPORT)
    }
