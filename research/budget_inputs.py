"""Study 073. Time is in days. Clock readout is in absolute 10^-18 units."""

import tomllib
from fractions import Fraction as Q

from .tone_inputs import GAIN, RESPONSE, ROOT

# Eq. 27 of Hees et al. with CODATA 2022 G at its central value.
# The amplitude in Eq. 28 is a one-significant-digit approximation.
GRAVITY = Q("6.67430e-11")
RHO = Q("0.4") * 10**15 * Q("1.602176634e-19")
PI_UP = Q("3.14159265358979323847")
UNIT = 8 * PI_UP * GRAVITY * RHO * 86400**2 * 10**18 / 299792458**2
ROUNDED = (2 * PI_UP) ** 2 * GAIN
COARSE = Q(44, 7) ** 2 * GAIN
CASES = {"tight": "9/5", "middle": "19/10", "standard": 2, "loose": 3}
CHECKS = {
    "zero": {"jitter": "0"},
    "point": {"point": True, "jitter": "0"},
    "wide": {"jitter": "1/2"},
    "swap": {"swap": True},
    "short": {"short": True},
}


def law(norm, ratio, fraction="1/100"):
    return {"law": {"gain": str(UNIT), "norm": norm, "fraction": fraction, "ratio": ratio}}


def local():
    # f(t)=20+3t-t² on a point grid. Every triple gives curvature two.
    return {
        "toy": {
            "readings": [[t, 20 + 3 * t - t * t, 1] for t in range(5)],
            "multiplier": 0,
            "losses": 2,
        },
        "diagonal": law(4, 1),
        "mild": law(4, 8),
        "split": law(4, 9),
        "pure": law(1, 32),
        "spare": law(4, 1, "1/250"),
        "field": {"gain": str(UNIT), "fractions": [1, "1/10", "1/20", "1/100"]},
    }


def archived():
    return local() | {
        k: tomllib.loads((ROOT / f"examples/budget/{k}.toml").read_text())
        for k in (*CASES, "single")
    }


def summary(spec):
    return {"response": str(RESPONSE), "losses": 2, "contrasts": spec}
