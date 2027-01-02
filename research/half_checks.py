"""Out-of-sample and independent controls for the universal distance theorem."""

import argparse
import json
from fractions import Fraction as F
from pathlib import Path
from random import Random

import numpy as np
from sympy import QQ_I

from physics_cas import copies, copies_lean, lab, paramfit, paramfit_lean, workflow
from physics_cas import copy_algebra as alg
from physics_cas.copy_algebra import check
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .half_data import conj, measure, qmatrix, samples, star
from .half_inputs import FLOW, OUT, features, load, models, recipe
from .kernel import audit_record

OBSERVATIONS = {
    "fit": (
        "HalfFit",
        "fit_certificate",
        142970858,
        2677312,
        "44e981cff066c717cbc8bfed56599bbbe1ddff6714d4120bb5a44339ff28475a",
    ),
    "kernel": (
        "Half",
        "universal",
        140737979,
        2633461,
        "3781e240f07f91fcf98f28813fd349be8234c2f8af1b00a9531fb1b04c338401",
    ),
    "split": (
        "HalfTrace",
        "trace_certificate",
        141860839,
        2655627,
        "7950eb1e8c3d66e3de51a53b4d4c4eb8038abf9b860782843fc0367b2216442e",
    ),
}


def archived(name, row):
    mod, thm, size, lines, digest = OBSERVATIONS[name]
    return audit_record(
        row,
        "PhysicsCAS." + mod,
        "CopyBound.Half." + thm,
        {"bytes": size, "lines": lines, "sha256": digest},
    )


def power(x):
    return (x.real * x.real + x.imag * x.imag).sum(axis=(1, 2))


def cube():
    """All arithmetic is on small integers including real and imaginary parts.

    With |Q_ij|<3 and P<81, each entry of 2 P I - 3 (QQ*+Q*Q)
    has magnitude below 324. Squaring and summing stays below 10^6.
    """
    digits = np.indices((3,) * 10).reshape(10, -1) - 1
    x, y, u, v, w = digits[:5] + 1j * digits[5:]
    q = np.array([[x, u, v], [u, y, w], [v, w, -x - y]]).transpose(2, 0, 1)
    s = q.conj().transpose(0, 2, 1)
    i = np.trace(q @ q, axis1=1, axis2=2)
    a, b = q @ s, s @ q
    p = power(q)
    r = p[:, None, None] * np.eye(3)
    k = power(2 * r - 3 * (a + b))
    check(np.array_equal(k, 6 * (i.real**2 + i.imag**2) + 3 * power(a - b)))
    normal = power(a - b) == 0
    worst = power(3 * b - r) == 0
    check(np.array_equal(worst, (i == 0) & normal) and np.array_equal(worst, k == 0))
    nonzero = p != 0
    check((p[worst & nonzero] == 12).all())
    return {
        "domain": "five independent Gaussian coordinates, parts from -1, 0, 1",
        "tested": len(q),
        "nonzero": int(nonzero.sum()),
        "nonzero_normal": int((normal & nonzero).sum()),
        "nonzero_trace2_zero": int(((i == 0) & nonzero).sum()),
        "nonzero_extreme": int((worst & nonzero).sum()),
        "nonzero_extreme_power": 12,
        "disagreements": 0,
    }


def direct(q, c, k):
    """Recompute all four averages without Laurent extraction or permutations."""
    p = sum(alg.squared(z) for row in q for z in row)
    t = alg.squared(c)
    s = star(q)
    a, b = alg.multiply(q, s), alg.multiply(s, q)
    m = alg.mat(
        lambda i, j: (QQ_I((2 - 2 * k) * p + t) if i == j else alg.ZERO) - a[i][j] - b[i][j]
    )

    def at(z):
        (a, b, d), (e, f, g), (h, i, j) = alg.mat(
            lambda x, y: m[x][y] - conj(z) * q[x][y] - z * s[x][y]
        )
        det = a * (f * j - g * i) - b * (e * j - g * h) + d * (e * i - f * h)
        check(not det.y)
        return F(str(det.x))

    one = at(c)
    two = (one + at(-c)) / 2
    four = (2 * two + at(alg.I * c) + at(-alg.I * c)) / 4
    # Freeze |c|². det at (-1+i x)c/2 has degree ≤3 in x. Its even
    # part is affine in x². Evaluate at x²=3 using x=0 and ±1.
    center = at(-c / 2)
    other = at((-1 + alg.I) * c / 2) + at((-1 - alg.I) * c / 2)
    three = (one + 2 * center + 3 * (other - 2 * center)) / 3
    return {1: one, 2: two, 3: three, 4: four}


def holdout(results, n=32):
    rng = Random(1701)

    def pair():
        return tuple(rng.randint(-4, 4) for _ in range(2))

    trials = [(qmatrix([pair() for _ in range(5)]), QQ_I(*pair())) for _ in range(n)]
    check(all(v not in samples() for v in trials))

    def val(poly, x):
        return sum(F(a) * x**p for p, a in enumerate(poly))

    predictions = {k: 0 for k in ("wide3", "wide4", "plain3", "plain4", "square3")}
    ks = [F(-1, 2), F(1, 3), F(1, 2), F(7, 6)]
    for j, (q, c) in enumerate(trials + samples()[8:]):
        f, r = measure(q, c)
        for k in ks:
            exact = direct(q, c, k)
            for order, y in exact.items():
                check(val(r[order], k) == y)
            for name in predictions:
                if name.startswith("wide"):
                    if j >= n:
                        continue
                elif k != F(1, 2):
                    continue
                solution = results[name]["solution"]
                guess = sum(
                    a * val(w, k) for a, w in zip(features(f, len(solution)), solution, strict=True)
                )
                check(guess == exact[int(name[-1])])
                predictions[name] += 1
    return {
        "seed": 1701,
        "fresh_pairs": n,
        "extra_for_restricted_features": 4,
        "parameter_probes": list(map(str, ks)),
        "direct_averages": (n + 4) * 4 * len(ks),
        "predictions": predictions,
        "errors": 0,
    }


def run(folder, lean=False):
    cases = models()
    check(FLOW.read_text() == recipe(cases))
    for name in OBSERVATIONS:
        archived(name, json.loads((OUT / f"{name}.json").read_text()))
    flow = workflow.run(FLOW)
    results = flow["results"]
    check(results.keys() == cases.keys())
    for name, (kind, _, data, status) in cases.items():
        engine, proofs = (copies, copies_lean) if kind == "copies" else (paramfit, paramfit_lean)
        row = engine.audit(results[name])
        check(data == load(name) and row["status"] == status)
        source = proofs.certificate(row)
        if lean:
            print(name, verify(source, theorem=THEOREM, also=proofs.LEMMAS), flush=True)
        lab.write_file(folder / (name + ".lean"), source)
        lab.write_file(folder / (name + ".json"), lab.encode(row))
    check(results["branches"]["rational"] == ["-2", "2"] and results["choose"]["rational"] == ["2"])
    check(results["square3"]["solution"] == [["1"], ["-1"], ["-3/2"]])
    lab.write_file(folder / "half.json", lab.encode(flow))
    lab.write_file(
        folder / "controls.json", lab.encode({"cube": cube(), "holdout": holdout(results)})
    )


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    args = p.parse_args()
    run(args.folder, args.verify)
