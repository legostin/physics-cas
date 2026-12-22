"""Study 039. Reuse the actual noisy outputs and the DESI transcription."""

import argparse
import tomllib
from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path

from physics_cas.drive_models import check
from physics_cas.drive_search import serialize

from .transport_inputs import BAO

EXAMPLES = Path(__file__).resolve().parents[1] / "examples/enclose"


def fields():
    prior = EXAMPLES.parent / "drive"
    raw = tomllib.loads((prior / "noisy.toml").read_text())
    directions = tomllib.loads((prior / "options.toml").read_text())["runs"]
    probes = {
        "gain": ["9/10", "11/10"],
        "slew": "1",
        "strength": "1",
        "error": "1/2000",
        "directions": [[name, d] for name, _, d, _ in directions],
    }
    return {k: raw[k] for k in ("channels", "data", "runs", "filters", "samples", "error")} | {
        "probes": probes
    }


def cosmology(factor=Q(1), powers=range(5), omit=None):
    readings = {}
    names = [f"p{i}" for i in powers]
    equations = []
    for raw in BAO.splitlines():
        key, z, _, _, v, e, _ = raw.split()
        if key == omit:
            continue
        c, h = Q(v), factor * Q(e)
        readings[key] = [str(10000 / (c + h) ** 2), str(10000 / (c - h) ** 2)]
        equations.append("+".join(f"p{i}*({1 + Q(z)})^{i}" for i in powers) + "-" + key)
    return {"unknowns": names, "equations": equations, "readings": readings, "terms": 2}


def distances(only=False):
    return {
        "powers": [1, 4] if only else list(range(5)),
        "top": 200000 if only else 150000,
        "cells": 2048,
        "digits": 5,
        "distances": [r.split()[1:6] for r in BAO.splitlines()],
    }


def cases():
    raw = fields()
    gaps = deepcopy(raw)
    gaps["data"]["pushE"][8][1] = "?"
    wide = deepcopy(raw)
    wide["probes"]["gain"] = ["1/2", "3/2"]
    # Fresh unfiltered instrument. Use u0=6/5, u1=1/7 and gain 21/20.
    seen = {"device": "pushG", "first": ["0", "6/5"], "second": ["0", "-53/70"], "monitor": "3/20"}
    return {
        "noisy": raw,
        "gaps": gaps,
        "wide": wide,
        "opened": raw | {"opened": seen},
        "desi": cosmology(),
        "joint": distances(),
        "alternative": distances(True),
    }


def rebuild(write=False):
    examples = cases()
    for name, spec in (examples | {"readings": examples["opened"]["opened"]}).items():
        path = EXAMPLES / (name + ".toml")
        text = serialize(spec)
        if write:
            path.write_text(text)
        check(text == path.read_text())
    return examples


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("--write", action="store_true")
    rebuild(p.parse_args().write)
