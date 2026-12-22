"""Regenerate the two metric benchmarks and the measured doublet contrasts."""

import argparse
import json
from fractions import Fraction as Q
from pathlib import Path
from random import Random

from physics_cas import bridge
from physics_cas.bridge_models import Map, check

ROOT = Path(__file__).resolve().parents[1]
PAIRS = [
    ("HP2", 2, "1/2", ("A29", "-1057829.8", "3.2"), ("A28", "9911200", "12")),
    ("HP4", 4, "1/2", ("A24", "4664269", "15"), ("A25", "6035373", "10")),
    ("HD8", 8, "3/2", ("A11", "770649504450.0", "8.3"), ("A12", "770649561584.2", "6.4")),
    ("HD12", 12, "3/2", ("A16", "799191710472.7", "9.4"), ("A17", "799191727403.7", "7.0")),
    ("DD8", 8, "3/2", ("A14", "770859195701.8", "6.3"), ("A15", "770859252849.5", "5.9")),
    ("DD12", 12, "3/2", ("A18", "799409168038.0", "8.6"), ("A19", "799409184966.8", "6.8")),
]


def series(name, part, offset, rows):
    data = "\n".join("  " + json.dumps(list(map(str, row))) + "," for row in rows)
    return f"""
[[series]]
name = "{name}"
part = "{part}"
offset = {json.dumps(offset)}
rows = [
{data}
]
"""


def doublets(blind=False):
    old = bridge.replay(ROOT / "reports/bridge/exchange.json")
    m = old["laws"][0]["maps"]["lines"]
    reduced = Map(tuple((s, tuple(e)) for s, *e in m["terms"]), m["reciprocal"])
    masses = [
        Q(r[3])
        for r in next(d for d in old["input"]["domain"] if d["name"] == "lines")["train"][:2]
    ]
    h, d = (reduced.evaluate((Q(1), a)) for a in masses)
    check(d / h == masses[1] * (1 + masses[0]) / (masses[0] * (1 + masses[1])))
    text = """# CODATA 2022. Each reported frequency divided by 1 kHz.
# A29 reversed. Free common origin per pair. See research/032-repair.md.
variables = ["n", "j", "mu"]
units = [[0], [0], [0]]
target = [0]
powers = [[-5,-1], [-2,2], [-2,3]]
shifts = [["0"], ["0","1/2","1","2"], ["0"]]
order = 10
max_terms = 1
"""
    for i, (label, n, j, low, high) in enumerate(PAIRS):
        mu = 1 if label.startswith("H") else d / h
        if i >= 3 and blind:
            low = (low[0], "?", low[2])
            high = (high[0], "?", high[2])
        text += series(
            label,
            "train" if i < 3 else "test",
            True,
            [
                [low[0], n, j, mu, *low[1:]],
                [high[0], n, Q(j) + 1, mu, *high[1:]],
            ],
        )
    return text


def response(u, m, q, b, broken):
    def potential(x):
        f = 1 - 2 * m * x + (q * x) ** 2
        angular = f - (q * x) ** 2 / 2 if broken else f
        return b * f + x**2 * angular

    # Exact centered stencil for the quartic potential.
    h = u / 100
    derivative = (
        potential(u - 2 * h) - 8 * potential(u - h) + 8 * potential(u + h) - potential(u + 2 * h)
    ) / (12 * h)
    return u - derivative / 2


def orbits(broken):
    rng = Random(32)
    text = """# Synthetic. Response = u'' + u. G = c = 1.
variables = ["u", "M", "Q", "b"]
units = [[-1], [1], [1], [-2]]
target = [-1]
powers = [[0,5], [0,4], [0,4], [0,2]]
order = 6
max_terms = 3
fixed = [["1",0,1,0,1]]
"""
    for label, part, count in (("massive", "train", 24), ("light", "test", 6)):
        rows = []
        for i in range(count):
            m = rng.randint(2, 10) if part == "train" else i + 11
            q = rng.randint(-m, m) if part == "train" or i else 0
            u = Q(1, rng.randint(4, 11) * m + rng.randint(0, 3))
            b = Q(1, (m * rng.randint(2, 6) + rng.randint(0, 3)) ** 2) if part == "train" else Q(0)
            rows.append([f"r{i}", u, m, q, b, response(u, m, q, b, broken), 0])
        text += series(label, part, False, rows)
    return text


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    for name, text in [
        ("orbits", orbits(False)),
        ("broken", orbits(True)),
        ("doublets", doublets()),
        ("blind", doublets(True)),
    ]:
        p = ROOT / "examples/repair" / (name + ".toml")
        if args.write:
            p.write_text(text)
        check(p.read_text() == text, f"Не воспроизводится {p}")


if __name__ == "__main__":
    main()
