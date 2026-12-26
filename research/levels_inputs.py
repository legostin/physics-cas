"""Atomic state data for 068. The calibration and two comparisons are separate."""

import argparse
from fractions import Fraction as Q
from pathlib import Path

from .campaign_inputs import write

U_HZ = 225234272185000000000000
M85, M87 = (Q(m) * U_HZ for m in ("84.9117897379", "86.9091805310"))
H85, H87 = 3035732439, 6834682611
# 85Rb low / high, 87Rb low / high. Each orientation is 85 minus 87.
ZHOU = (
    ("ac", "1.5", "3.2"),
    ("ad", "-0.6", "3.7"),
    ("bc", "-2.5", "4.1"),
    ("bd", "-2.7", "3.6"),
)


def window(mid, width, sigma):
    return [str(Q(mid) + s * Q(width) * sigma) for s in (-1, 1)]


def eta(pair):
    return {"eta": list(pair), "scale": "10000000000"}


def rubidium(sigma=1):
    return {
        "states": dict(zip("abcd", map(str, (M85, M85 + H85, M87, M87 + H87)), strict=True)),
        "reference": "c",
        "lines": {"h85": ["a", "b"], "h87": ["c", "d"]},
        "observations": {
            f"r{i}": eta(k) | {"band": window(x, y, sigma)} for i, (k, x, y) in enumerate(ZHOU, 1)
        },
        "targets": {
            "hf85": eta("ab"),
            "hf87": eta("cd"),
            "upper": eta("bd"),
            "clock": {"drift": ["h85", "h87"]},
        },
        "precision": 80,
    }


def inputs():
    # A clock response depends on two different accelerations. Its marginal
    # range and that of the state comparison need not be jointly attainable.
    toy = {
        "states": {"a": "10", "b": "11", "c": "12"},
        "reference": "a",
        "lines": {"first": ["a", "b"], "second": ["a", "c"]},
        "observations": {
            "fixed": {"ratio": ["c", "a"], "band": ["1", "1"]},
            "free": {"ratio": ["b", "a"], "band": ["1", "2"]},
        },
        "targets": {"motion": {"eta": ["b", "a"]}, "clock": {"drift": ["first", "second"]}},
        "joint_laws": True,
    }
    return {
        "example": toy,
        "possible": {"opened": {"motion": ["2/3", "2/3"], "clock": ["11", "11"]}},
        "conflict": {"opened": {"motion": ["2/3", "2/3"], "clock": ["0", "0"]}},
        "rubidium": rubidium(),
        "bragg": {"opened": {"hf87": window("0.9", "2.7", 1)}},
        # Sign-agnostic envelope 1.6 + 2(1.8 + 3.4) in units of 10^-12.
        "stanford": {"opened": {"upper": window("0", "0.12", 1)}},
        "wide": rubidium(2),
        "both": {"opened": {"hf87": window("0.9", "2.7", 2), "upper": window("0", "0.12", 1)}},
        "fake": {"opened": {"hf87": ["5", "5"]}},
        "equality": {"opened": {"clock": ["0", "0"]}},
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", type=Path, required=True)
    folder = parser.parse_args().write
    folder.mkdir(parents=True, exist_ok=True)
    write(folder, inputs)
