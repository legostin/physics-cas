"""Study 076. Rules fixed in 075, followed by later optical ratios and separate controls."""

import tomllib
from datetime import date
from fractions import Fraction as Q
from pathlib import Path

from .anchor_inputs import DECADE, TRIAL

ROOT = Path(__file__).resolve().parents[1]
FLOW = ROOT / "examples/workflow/holdout.toml"
REFERENCE = Q("1.4959916185449")
FROZEN = "de917e7ff3735e08f2ee725507e47121006e6592"
PROTOCOL = "4ec7e928e614eea6b68f9e2baae2edf725b813216ae397b52617133501f9b874"
FORECAST = "a6170eb2b6047f23804baaba8035f7b03fff43cb8ff74239e8db1915d7239174"
LABELS = ("ptb", "means", "network", "suspect", "alternative", "satellite")
DAILY = ("daily", "faults")


def mjd(s):
    return (date.fromisoformat(s) - date(1858, 11, 17)).days


def frozen():
    models = {
        k: {n: v for n, v in case.items() if n != "background"}
        for k, case in (("long", TRIAL), ("decade", DECADE))
    }
    models["affine"] = {
        "reference": 58400,
        "offset": "7538457635769/13924604000",
        "drift": "612139/6278000",
    }
    models["constant"] = {"reference": 58400, "offset": "3482219657/6450375", "drift": "0"}
    return {
        "models": models,
        "primary": 2,
        "levels": [1, 2, 3],
        "scale": {"base": str(REFERENCE), "unit": "1/1000000000000000000"},
    }


def observations():
    # Columns in 075 units. Closed windows include the last named day.
    sr4 = {
        "C0": [60059, 60061, "587.0", "24.9", "0.05"],
        "C1": [60367, 60386, "586.9", "8.1", "0.05"],
        "C2": [60579, 60594, "583.9", "8.7", "0.05"],
        "C3": [60719, 60727, "589.6", "6.9", "0.05"],
    }
    after = {"laserTwo": [mjd("2025-09-01"), mjd("2026-01-01"), 570, 15, "0.5"]}
    # The paper also reports a single combined value. Keep outside the four-campaign test.
    combined = {"weighted": [60059, 60727, "588.1", "6.5", "0.05"]}
    npl = {
        "NPL_E3_NPL_Sr1": {
            "rocitSeven": [59647, 59671, 525, 36, "0.5"],
            "marchEight": [60016, 60035, 563, 23, "0.5"],
        },
        "PTB_E3_NPL_Sr1": {"marchTen": [60018, 60064, 560, 22, "0.5"]},
    }
    suspect = {
        "PTB_E3_Sr3_old": {
            "schwarz": [mjd("2021-01-01"), mjd("2022-01-01"), 658, 22, "0.5"],
            "rocitEight": [59638, 59675, 659, 8, "0.5"],
            "uncorrected": [60009, 60065, "636.2", "6.4", "0.05"],
            "hausser": [mjd("2024-03-01"), mjd("2024-04-01"), 615, 9, "0.5"],
            "laserOne": [mjd("2025-03-01"), mjd("2025-07-01"), 632, 8, "0.5"],
        },
        "PTB_E3_SYRTE_Sr2": {"rocitNine": [59638, 59671, 897, 32, "0.5"]},
    }
    # Same 2022 campaign with a different reduction, never use as an extra measurement.
    alt = {
        "PTB_E3_Sr3_old": suspect["PTB_E3_Sr3_old"]
        | {"rocitEight": [mjd("2022-03-01"), mjd("2022-04-01"), 664, 6, "0.5"]}
    }
    satellite = {
        key: {"rocit" + str(n): [59630, 59676, y, u, 5]}
        for n, (key, y, u) in enumerate(
            [
                ("NPL_E3_PTB_Sr3", 590, 560),
                ("NPL_E3_SYRTE_Sr2", 660, 480),
                ("PTB_E3_NPL_Sr1", 510, 250),
                ("PTB_E3_SYRTE_Sr2", 940, 150),
            ],
            20,
        )
    }
    return {
        label: {"series": series}
        for label, series in zip(
            LABELS,
            [
                {"PTB_E3_Sr4": sr4, "PTB_E3_Sr3_new": after},
                {"PTB_E3_Sr4": combined, "PTB_E3_Sr3_new": after},
                npl,
                suspect,
                alt,
                satellite,
            ],
            strict=True,
        )
    }


def toy():
    rules = {
        "models": {
            "pulse": {
                "reference": 0,
                "offset": 0,
                "drift": 0,
                "period": 4,
                "cos": 4,
                "sin": 0,
                "slow": 8,
                "slow_center": 0,
            },
            "flat": {"reference": 0, "offset": 0, "drift": 0},
        },
        "levels": [1, 2, 3],
        "primary": 2,
    }
    # Shape (4,0,0,0,-4,0,0,0,4) plus 20 - 2t.
    good = {
        f"t{i}": [i, i, 20 - 2 * i + y, "0.1"] for i, y in enumerate([4, 0, 0, 0, -4, 0, 0, 0, 4])
    }
    bad = good | {"t6": [6, 6, 10, "0.1"]}
    return {
        "toy": rules,
        "drift": {"series": {"sensor": good}},
        "fault": {"series": {"sensor": bad}},
    }


def inputs():
    return toy() | {"frozen": frozen()} | observations()


def archived():
    return inputs() | {
        key: tomllib.loads((ROOT / f"examples/holdout/{key}.toml").read_text()) for key in DAILY
    }
