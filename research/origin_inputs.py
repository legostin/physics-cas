"""Geometric model grammar and external data for study 069."""

import argparse
from fractions import Fraction as Q
from pathlib import Path

from .calibrate_inputs import isotope, materials
from .campaign_inputs import write
from .coherence_inputs import solar
from .orbit_inputs import sources

OBS = {"delay": ["-5/2", "67/10"], "clock": ["-8000", "36000"]}


def matter(r):
    return {
        "qcd": str(1 - sum(Q(r[k]) for k in ("q", "electron", "delta"))),
        "alpha": str(r["alpha"]),
    }


def geometric(strong=6, weak=23):
    data = materials()
    bodies = {k: matter(data[k]) for k in ("TA6V", "PtRh", "Be", "Ti", "Al")}
    bodies.update({s: matter(r["charge"]) for s, r in sources().items()})
    tests = {k: v | {"scale": "1000000000000000"} for k, v in solar(4)["observations"].items()}
    return {
        "dimensions": list(range(1, 7)),
        "sectors": ["hyper", "weak", "color"],
        "slopes": {"qcd": f"-{strong}*color", "alpha": f"-({100 - weak}*hyper+{weak}*weak)/100"},
        "bodies": bodies,
        "observations": tests,
        "targets": {
            "delay": {"delay": True, "source": "Sun", "reference": "Earth", "scale": "100000"},
            "clock": {
                "variation": "alpha",
                "source": "Sun",
                "reference": "Earth",
                "scale": "1000000000000",
            },
        },
    }


def include_atoms():
    g = geometric()
    g["bodies"].update(
        Rb85=matter(isotope(37, 85, "84.9117897379", False)),
        Rb87=matter(isotope(37, 87, "86.9091805310", False)),
        # Simplified hyperfine response: me^2 alpha^4 / Lambda, magnetic
        # moments with logarithmic quark sensitivities 0.064 and -0.015.
        line85={"qcd": "-1.064", "alpha": "4"},
        line87={"qcd": "-0.985", "alpha": "4"},
    )
    g["atoms"] = {
        "prefix": "rb",
        "source": "Earth",
        "ground": {"a": "Rb85", "c": "Rb87"},
        "lines": {"h85": "line85", "h87": "line87"},
    }
    return g


def toy():
    return {
        "dimensions": [1],
        "sectors": ["field"],
        "slopes": {"strength": "-field"},
        "bodies": {"Attractor": {}, "Neutral": {}, "Active": {"strength": "1"}},
        "observations": {
            "fall": {"source": "Attractor", "pair": ["Active", "Neutral"], "band": ["0", "1/4"]}
        },
        "targets": {
            "rate": {"variation": "strength", "source": "Attractor", "reference": "Neutral"}
        },
    }


def inputs():
    return {
        "toy": toy(),
        "shared": {"overlap": ["0", "1"]},
        "toy_signal": {"opened": {"rate": ["-1/5", "-1/5"]}},
        "base": geometric(),
        "atoms": include_atoms(),
        "check": {"opened": OBS},
        "linked": {"required": ["volume", "hyper", "weak", "color"], **geometric()},
        "witness": {"select": ["d6m0_6_6_1"]},
        "ceiling": {"opened": {"clock": ["-8", "-8"]}},
        "recover": {"simulate": "clock"},
        "refute": {"opened": {"delay": ["0", "0"]}},
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", type=Path, required=True)
    folder = parser.parse_args().write
    folder.mkdir(parents=True, exist_ok=True)
    write(folder, inputs)
