"""Clock protocols for 072. The frequency grid is independent of the values."""

import tomllib

from .coherence_inputs import ROOT

BANDS = {"long": ([250, 1600], 2), "span": ([100, 1600], "1.8")}
PROBES = [100, 118, 200, 250, "365.25", 400, 800, 1600]
SPLITS = tuple(range(60, 95, 5))
COMMON = {"reference": 58400, "drift": True, "jitter": "0.05"}
GRID = [100, 1600, 180]


def fixture(start, stop, change=1):
    return [[i, 10 + 2 * i + change * (4, 3, -4, -3)[i % 4], 1] for i in range(start, stop)]


def local():
    return {
        "toy": {"readings": fixture(0, 12), "drift": True, "grid": [2, 8, 12]},
        "later": {"readings": fixture(12, 20)},
        "inverted": {"readings": fixture(12, 20, -1)},
        "ambiguous": {
            "readings": fixture(0, 12),
            "drift": True,
            "band": [3, 5],
            "depth": 2,
            "target": 1,
        },
    }


def archived():
    return local() | {
        k: tomllib.loads((ROOT / f"examples/sweep/{k}.toml").read_text()) for k in BANDS
    }
