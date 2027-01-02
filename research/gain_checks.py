"""Retrospective search for an upper boundary, plus independent exact challenges."""

import argparse
import json
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import isqrt
from pathlib import Path

from physics_cas import copies, copies_lean, lab, paramfit, workflow
from physics_cas.adaptive import outline
from physics_cas.copy_algebra import check
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .gain_inputs import CASES, FLOW, OUT, load, recipe
from .kernel import audit_record

OBSERVATIONS = {
    "diagonal": (
        "GainDiagonal",
        "diagonal_error",
        70706909,
        1330140,
        "433d42c2f2daad21fd5122a8cd475d7f808944f30cba740bb97e9612e49caad0",
    ),
    "bound": (
        "GainBound",
        "bound",
        215811937,
        4020056,
        "7f080e168df0e2b9c56c544104f051fbfd9fe676fc88e00e30aad54cd72e85ee",
    ),
    "overlap": (
        "Gain",
        "overlap",
        228139159,
        4264986,
        "ea2905b358fa09554e855dfc072afcb3e95c7b43fae3a9b62ca5c7cec0accc07",
    ),
    "box": (
        "GainBox",
        "readout",
        228690686,
        4274672,
        "48469c5758d740f6d0db8f8484f238dcbfd01db7f2da5827b366f0b7f9eedf44",
    ),
}


def archived(name, row):
    mod, thm, size, lines, digest = OBSERVATIONS[name]
    return audit_record(
        row,
        "PhysicsCAS." + mod,
        "CopyBound.Gain." + thm,
        {"bytes": size, "lines": lines, "sha256": digest},
    )


def targets(n):
    """P, |tr Q²|², and twice the best squared error from the diagonal lemma."""
    for a, b, c, d in product(range(-n, n + 1), repeat=4):
        e, h = -a - c, -b - d
        power = [a * a + b * b, c * c + d * d, e * e + h * h]
        p = sum(power)
        if p:
            re = a * a - b * b + c * c - d * d + e * e - h * h
            im = 2 * (a * b + c * d + e * h)
            yield p, re * re + im * im, 2 * p - 3 * max(power)


def scan(n):
    # Training only sees rational abscissas. The test below puts all radicals back.
    points = Counter((F(isqrt(s), p), F(r, 2 * p)) for p, s, r in targets(n) if isqrt(s) ** 2 == s)
    lines = []
    for a, b in outline(points):
        if b <= 0:
            continue
        m = -a / b
        k = max(y - m * x for x, y in points)
        on = sorted((x, y) for x, y in points if y == m * x + k)
        fit = paramfit.study(
            {"features": [[1, str(x)] for x, y in on], "rhs": [[str(y)] for x, y in on]}
        )
        paramfit.audit(fit)
        check(fit["rank"] == 2 and fit["solution"] == [[str(k)], [str(m)]])
        lines.append(
            {
                "slope": str(m),
                "intercept": str(k),
                "touches": len(on),
                "readings": sum(points[x] for x in on),
                "support": [[str(x), str(y)] for x, y in on],
            }
        )
    return {
        "radius": n,
        "rational_readings": points.total(),
        "unique_points": len(points),
        "upper": lines,
    }


def stress(model, n=7):
    """Check the proposed support without extracting a rounded square root."""
    slope = F(model["slope"])
    constant = F(model["intercept"])
    check(slope <= 0)
    total = violations = hits = irrational = 0
    for p, s, r in targets(n):
        v = 2 * constant * p - r
        sq = 4 * s * slope**2
        violations += int(v < 0 or v * v < sq)
        hits += int(v >= 0 and v * v == sq)
        irrational += int(isqrt(s) ** 2 != s)
        total += 1
    return {
        "radius": n,
        "tested": total,
        "irrational": irrational,
        "violations": violations,
        "hits": hits,
    }


def challenge():
    trials = []
    for n in (1, 2):
        trial = scan(n)
        (line,) = trial["upper"]
        trial["stress"] = stress(line)
        trials.append(trial)
    check(trials[0]["stress"]["violations"] > 0 and trials[1]["stress"]["violations"] == 0)
    check(trials[1]["upper"][0]["intercept"] == "1/2" and trials[1]["upper"][0]["slope"] == "-1/4")
    return {
        "input": "diag(a+ib, c+id, -a-c-i(b+d)), independent integers in [-radius,radius] except zero",
        "coordinates": ["abs(tr Q^2)/P", "d^2/P"],
        "reconstructions": trials,
    }


def run(folder, lean=False):
    check(FLOW.read_text() == recipe())
    for name in OBSERVATIONS:
        archived(name, json.loads((OUT / f"{name}.json").read_text()))
    flow = workflow.run(FLOW)
    results = flow["results"]
    check(results.keys() == CASES.keys())
    for name, (_, data, status) in CASES.items():
        row = copies.audit(results[name])
        check(data == load(name) and row["status"] == status)
        source = copies_lean.certificate(row)
        if lean:
            print(name, verify(source, theorem=THEOREM, also=copies_lean.LEMMAS), flush=True)
        lab.write_file(folder / (name + ".lean"), source)
        lab.write_file(folder / (name + ".json"), lab.encode(row))
    check(results["forget_one"] == results["forget_two"])
    check(results["complete"]["cubic"] == results["wave"]["cubic"] == ["6", "0"])
    check(results["near"]["maximum_sq"] == results["far"]["maximum_sq"])
    lab.write_file(folder / "gain.json", lab.encode(flow))
    lab.write_file(folder / "controls.json", lab.encode(challenge()))


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    args = p.parse_args()
    run(args.folder, args.verify)
