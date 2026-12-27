"""A prospective three-date contrast for two fixed examples. No future data in the repository."""

import argparse
import json
import tomllib
from datetime import date, timedelta
from fractions import Fraction as Q
from math import cos, pi, sin
from pathlib import Path

from physics_cas import lab
from physics_cas.anchor_geometry import check
from physics_cas.beat_plan import open_plan, schedule

from .anchor_inputs import DECADE, ROOT, TRIAL, day

NAMES = ["affine", "long", "decade"]
FIRST = "2027-02-01"
END = "2028-01-01"


def nominal(m, t):
    h = t - m["reference"]
    s = 2 * pi * (h - m["slow_center"]) / m["slow"]
    z = 2 * pi * h / float(m["period"])
    return cos(s) * (float(m["cos"]) * cos(z) + float(m["sin"]) * sin(z))


def forecast():
    first = day(FIRST)
    models = [TRIAL, DECADE]
    p = schedule(models, str(first + Q(1, 2)), day(END) - first, 90, "1/2")
    dates = [(date(1858, 11, 17) + timedelta(days=int(Q(t)))).isoformat() for t in p["times"]]
    check(dates == ["2027-03-09", "2027-05-13", "2027-07-17"])
    for row, (a, b) in zip(models, p["intervals"][1:], strict=True):
        x, y, z = [nominal(row, float(Q(t))) for t in p["times"]]
        check(float(Q(a)) < y - (x + z) / 2 < float(Q(b)))
    return {
        "models": NAMES,
        "inputs": models,
        "label": "PTB Yb+ E3 / Sr, absolute 10^-18",
        "dates_utc": dates,
        "range": [FIRST, END],
        "end_excluded": True,
        "max_step": 90,
        "centroid": "12:00 UTC",
        "window_radius_days": "1/2",
        "plan": p,
    }


def evaluate(frozen, record):
    check(record.get("label") == frozen["label"], "Проверьте отношение частот и единицы измерения")
    out = open_plan(frozen["plan"], {k: v for k, v in record.items() if k != "label"})
    return out | {"consistent": [frozen["models"][i] for i in out["accepted"]]}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("observations", type=Path)
    a = parser.parse_args()
    original = json.loads((ROOT / "reports/anchor/forecast.json").read_text())
    check(forecast() == original, "Сохранённый прогноз изменён")
    print(lab.encode(evaluate(original, tomllib.loads(a.observations.read_text()))))


if __name__ == "__main__":
    main()
