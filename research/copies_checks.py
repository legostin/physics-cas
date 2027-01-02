"""Finite controls for a rank defect and for the sharp distance theorem."""

import argparse
from fractions import Fraction as Q
from itertools import product
from math import prod
from pathlib import Path

import numpy as np
from sympy import QQ_I

from physics_cas import copies, copies_lean, lab, workflow
from physics_cas import copy_algebra as alg
from physics_cas.copy_algebra import check
from physics_cas.copy_discover import COORDS, learned
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .copies_inputs import CASES, FLOW, load, recipe


def cube():
    """Integer-valued components of every intermediate are below 2**53.

    The entries of Q are bounded by 3 in modulus, those of Q² by 27,
    |I| ≤ 81, |J| ≤ 729. There is no floating-point division or root.
    """
    digits = np.indices((3,) * 10).reshape(10, -1) - 1
    variables = dict(zip(COORDS, digits[:5] + 1j * digits[5:], strict=True))
    x, y, u, v, w = variables.values()
    q = np.array([[x, u, v], [u, y, w], [v, w, -x - y]]).transpose(2, 0, 1)
    m = q @ q
    i = np.trace(m, axis1=1, axis2=2)
    j = np.trace(m @ q, axis1=1, axis2=2)
    scalar = i * i * i == 6 * j * j
    a = np.where((i == 0)[:, None, None], q, q * i[:, None, None] + j[:, None, None] * np.eye(3))
    passed = np.ones(i.shape, dtype=bool)
    for x, y, k in product(range(3), repeat=3):
        passed &= a[:, x, y] * a[:, k, k] == a[:, x, k] * a[:, y, k]
    laws = np.array(
        [sum(c * prod(variables[v] for v in word) for c, word in row) for row in learned()]
    )
    check(np.array_equal((laws == 0).all(axis=0), passed))
    check((~passed | scalar).all())
    dual = [(passed, "single"), (~passed & scalar, "false_scalar_pass"), (~scalar, "failed_scalar")]
    count = {name: int(mask.sum()) for mask, name in dual}
    for k, mask in (("vanishing_quadratic", i == 0), ("nonzero_quadratic", i != 0)):
        count[k] = int(np.count_nonzero(mask & scalar & ~passed))
        check(count[k] > 0)
    return {
        "domain": "five independent complex coordinates, all parts in -1, 0, 1",
        "tested": len(q),
        "counts": count,
        "cubic_minor_disagreements": 0,
    }


def pairing(q, p):
    return sum(QQ_I(q[i][j].x, -q[i][j].y) * p[i][j] for i, j in product(range(3), repeat=2))


def directions(results):
    """For each nonzero Gaussian vector project onto its whole complex line."""
    samples = [name for name, row in results.items() if row["input"]["mode"] == "wave"]
    minimum = {name: None for name in samples}
    matrices = {k: alg.wave(*copies.amplitudes(results[k]["input"])) for k in samples}
    hits = 0
    for s in product((-1, 0, 1), repeat=6):
        if not any(s):
            continue
        p = alg.make(QQ_I(1), [QQ_I(s[i], s[i + 3]) for i in range(3)])
        pp = pairing(p, p)
        check(not pp.y and pp.x > 0)
        for name, q in matrices.items():
            v = alg.squared(pairing(p, q))
            left = Q(results[name]["norm_sq"]) - v / Q(str(pp.x))
            check(left >= Q(results[name]["distance_sq"][0]))
            m = minimum[name]
            if m is None or left < m:
                minimum[name] = left
        hits += 1
    return {
        "directions_per_input": hits,
        "input_direction_pairs": len(samples) * hits,
        "smallest_squared_residual": {k: str(v) for k, v in minimum.items()},
        "violations": 0,
    }


def run(folder, lean=False):
    from .copies_figure import figure

    check(FLOW.read_text() == recipe())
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
    check(results["contact"]["distance_sq"] == ["17/18"] * 2)
    check(results["blind"]["quadratic"] == results["axial"]["quadratic"])
    check(results["blind"]["cubic"] == results["axial"]["cubic"])
    check(results["blind"]["single"] != results["axial"]["single"])
    lab.write_file(folder / "copies.json", lab.encode(flow))
    lab.write_file(
        folder / "controls.json", lab.encode({"tensors": cube(), "lines": directions(results)})
    )
    lab.write_file(folder / "distance.svg", figure())


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    args = p.parse_args()
    run(args.folder, args.verify)
