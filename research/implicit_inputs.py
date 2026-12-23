"""Rebuild the two benchmarks from the archived SPARC conversion and an independent generator."""

import sys
import tomllib
from fractions import Fraction as Q
from pathlib import Path

import sympy as sp

from physics_cas.drive_search import serialize
from physics_cas.implicit_models import check
from physics_cas.lab import write_file

ROOT = Path(__file__).resolve().parents[1]
EX = ROOT / "examples/implicit"


def load(name):
    return tomllib.loads((EX / (name + ".toml")).read_text())


def galaxies(factor=Q("1.08")):
    source = tomllib.loads((ROOT / "examples/scaling/galaxies.toml").read_text())
    rounding = Q(source["error"])
    rows = []
    for name, x, y in sorted(source["train"] + source["pool"]):
        low, high = map(Q, y) if isinstance(y, list) else (Q(y) / rounding, Q(y) * rounding)
        rows.append([name, x, [str(low / factor), str(high * factor)]])
    return rows


def around(value, radius):
    return [str(value - radius), str(value + radius)]


def reading(q, r):
    # Source parameters are used for generating readings only. Do not
    # pass them, true values of w, or the sign of the branch to the search.
    a = sp.Rational(11, 336)
    x = sp.Rational(q * r) ** 2 / 16
    u = x / (1 + x) ** 2
    w = 1 - 2 * u - u * u / 2
    z = sp.Rational(5, 4) * 2 * (1 - a) / (w + sp.sqrt(w * w - 4 * a * (1 - a)))
    center = Q(int(sp.floor(z * 10**7 + sp.Rational(1, 2))), 10**7)
    return around(center, Q(1, 2000))


def build():
    rows = galaxies()
    yield (
        "galaxies",
        {
            "variables": ["gbar", "gobs"],
            "limits": [1, 2, "1"],
            "degree": 3,
            "train": rows[1::2],
            "depth": 8,
            "probes": [[name, x, ["1/10", "12"]] for name, x, _ in rows[::2]],
        },
    )
    yield "odd", {"opened": {name: y for name, _, y in rows[::2]}}
    yield "all", {"variables": ["gbar", "gobs"], "limits": [1, 2, "1"], "degree": 3, "train": rows}
    delta = Q(1, 10000)
    yield (
        "profile",
        {
            "degree": 2,
            "data": [
                ["lapse", "1/5", around(Q(29, 20), delta)],
                ["lapse", "4/5", around(Q(29, 5), delta)],
                ["radius", "1/5", "4", around(Q(1, 2), delta)],
            ],
            "points": {"middle": ["2", "2", "101/100"]},
        },
    )
    targets = [
        ("inner", 2, Q(3, 4)),
        ("outer", 8, Q(3, 4)),
        ("shoulder", 3, Q(1)),
        ("near", 7, Q(1, 2)),
    ]
    yield (
        "cylinder",
        {
            "degree": 4,
            "depth": 10,
            "train": [
                [name, "4", str(r), reading(4, r)]
                for name, r in (("axis", Q(0)), ("side", Q(1, 4)), ("center", Q(1)))
            ],
            "probes": [[name, str(q), str(r), ["1", "4"]] for name, q, r in targets],
        },
    )
    responses = {name: reading(q, r) for name, q, r in targets}
    yield "fields", {"opened": responses}
    shifted = [str(Q(v) + Q(1, 50)) for v in responses["near"]]
    yield "drift", {"opened": responses | {"near": shifted}}


def rebuild(record=False):
    for name, spec in build():
        if record:
            write_file(EX / (name + ".toml"), serialize(spec))
        check(load(name) == spec, "Изменена таблица " + name)


if __name__ == "__main__":
    rebuild(sys.argv[1:] == ["--record"])
