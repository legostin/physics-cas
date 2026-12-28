"""Independent finite rank witnesses, interpolation and physical reconstruction for 078."""

import argparse
import cmath
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product
from math import prod
from pathlib import Path
from random import Random

from physics_cas import alignment_lean, lab, workflow
from physics_cas.alignment_geometry import controls
from physics_cas.anchor_geometry import compile_model
from physics_cas.lean import verify
from physics_cas.spectral_relations import check
from physics_cas.synthesis_lean import THEOREM

from .alignment_inputs import FLOW, PAIR, SLOTS, archived, forms, inputs


def fingerprint(perturbed):
    """Full nonzero minors from independent integer substitutions."""
    rng = Random(8173)
    modulus = 1009
    columns = [t for degree in range(5) for t in combinations_with_replacement(range(6), degree)]
    rows = {}
    for _ in range(226):
        p, q, a, b, e, t, g, w = (rng.randint(-47, 47) for _ in range(8))
        h = 2 * a * b * e
        k = (a * a - b * b) * e
        z = (
            h * p * p,
            -h * q * q,
            2 * k * p * q,
            (t + h * g) * p * p,
            (t - h * g) * q * q,
            2 * (k * g + (w if perturbed else 0)) * p * q,
        )
        row = [prod(z[i] for i in word) % modulus for word in columns]
        for i, coef in enumerate(row):
            if not coef:
                continue
            if i not in rows:
                f = pow(coef, -1, modulus)
                rows[i] = [v * f % modulus for v in row]
                break
            basis = rows[i]
            for j in range(i, len(columns)):
                row[j] = (row[j] - coef * basis[j]) % modulus
    return [sum(i < n for i in rows) for n in (7, 28, 84, 210)]


PROOFS = [
    "simple",
    "blind",
    "noise",
    "reject",
    "merged",
    "fault",
    "geometry",
    "direct",
    "one",
    "unmixed",
    "maximal",
    "fine",
    "hidden",
    "visible",
    "phase",
    "sign",
    "off",
]


def count(n, edges):
    axes = Counter(tuple(t[i] * t[j] for i, j in edges) for t in product((-1, 0, 0, 1), repeat=3))
    z = (0,) * len(edges)
    result = Counter({z: 1})
    for _ in range(n):
        step = Counter()
        for row, total in result.items():
            for value, c in axes.items():
                step[tuple(a + b for a, b in zip(row, value, strict=True))] += total * c
        result = step
    check(sum(result.values()) == 64**n)
    check(len(result) == (2 * n + 1) ** len(edges))
    return result[z]


def quadratic(points):
    # Recover Bernstein coefficients via interpolation at 0, 1/2, 1 on each axis.
    z = points.copy()
    for i in range(3):
        for key in z:
            if key[i] == 1:
                a, b = (key[:i] + (r,) + key[i + 1 :] for r in (0, 2))
                z[key] = 2 * z[key] - (z[a] + z[b]) / 2
    return z


def independent(src, signs, edges):
    params = list(product(range(3), repeat=3))
    rows = []
    for i, j in edges:
        grid = {}
        axis = tuple(int(k in (i, j)) for k in range(3))
        for a, n, b in params:
            _, (x, y, _) = forms(signs, [axis], w=Q(22 + a, 100), K=5 + b, t=Q(n - 1), src=src)
            grid[a, n, b] = (x - y) / 2
        rows.append(quadratic(grid))
    return sorted((rows[0][k], rows[1][k]) for k in params)


def check_geometry(record):
    cat = record["catalogue"]
    data = {}
    for name, profile in cat["profiles"].items():
        signs = tuple(1 if v == "P" else -1 for v in name[3:])
        edges = profile["edges"]
        check(count(SLOTS, edges) == profile["balanced"])
        if not edges:
            continue
        test = {}
        for src, info in profile["sources"].items():
            geometry = record["input"]["geometry"] | {"source": src}
            m = compile_model(geometry, PAIR)
            rows, ends = controls(m, PAIR, signs, edges)
            check(independent(src, signs, edges) == sorted(rows))
            x, y = map(Q, info["ratio"])
            check(x == min(b / a for a, b in ends) and y == max(b / a for a, b in ends))
            item = info["first"]
            u, v = item["correlations"]
            n = item["count"]
            check(info["status"] == "attained" and n == max(abs(u), abs(v)) and x <= Q(-u, v) <= y)
            check(sum(j for j, _ in item["axes"]) == n)
            for k, (i, j) in enumerate(edges):
                check(sum(c * z[i] * z[j] for c, z in item["axes"]) == [u, v][k])
            # Brute check the minimum denominator in the reduced orientation.
            l, h = map(Q, item["fraction_interval"])
            for j in range(1, n):
                check(
                    (l.numerator * j + l.denominator - 1) // l.denominator
                    > h.numerator * j // h.denominator
                )
            test[src] = n
        joint = profile["joint"]
        if name == "mixPPN":
            check(not joint)
            suppressed = [(-1, 1, 1)] * 2 + [(0, 1, 1)] * 5
            for src, w, t in product(("Earth", "Sun"), (5, 6, 7), (-1, 0, 1)):
                _, (x, y, _) = forms(signs, suppressed, w=Q(2, 9), K=w, t=Q(t), src=src)
                check(x == y)
        else:
            check(joint["sharp"] and Q(joint["lower"]) > 0)
        data[name] = {"first": test, "joint": joint and joint["lower"]}
    return data


def resynthesize(record):
    """Numerically resample the reconstructed real waves as a check on phase conventions."""
    z = record["observation"]["realization"]

    def pair(key):
        return complex(*map(Q, z[key]))

    a, b = cmath.sqrt(pair("slow_squared")), cmath.sqrt(pair("fast_squared"))
    h, t, g, k2 = [
        float(Q(z[key])) for key in ("diagonal", "identity", "proportional", "mixed_squared")
    ]
    data = {
        key: complex(float(Q(u)), float(Q(v)))
        for key, (u, v, _) in record["input"]["readings"].items()
    }
    k = min((k2**0.5, -(k2**0.5)), key=lambda m: abs(2 * m * a * b - data["Xc"]))
    n, m = record["input"]["frequencies"]
    waves = []
    for j in range(64):
        phase = 2j * cmath.pi * j / 64
        x = (a * cmath.exp(n * phase)).real
        y = (b * cmath.exp(m * phase)).real
        X = h * (x * x - y * y) + 2 * k * x * y
        Y = t * (x * x + y * y) + g * X
        waves.append((X, Y))
    for i, sensor in enumerate("XY"):
        for label, f in zip("abc", (2 * n, 2 * m, n + m), strict=True):
            val = (
                sum(row[i] * cmath.exp(-2j * cmath.pi * j * f / 64) for j, row in enumerate(waves))
                / 16
            )
            check(abs(val - data[sensor + label]) < 1e-10)


def validate(results):
    r = {k: results[k] for k in inputs()}
    table = r["geometry"]
    data = check_geometry(table)
    ranks = {}
    for name, v in table["library"].items():
        ranks[name] = fingerprint(name == "perturbed")
        check(ranks[name] == [x["rank"] for x in v])
    for k, l in (("blind", "hit"), ("direct", "returned")):
        actual = r[l]["input"]["readings"]["Yc"]
        expected = r[k]["observation"]["prediction"]["Yc"]
        check(list(map(Q, actual)) == list(map(Q, expected)))
    check(r["merged"]["observation"]["realization"]["overlap"] == ["8", "-24"])
    for k in ("phase", "sign"):
        check(r[k]["observation"]["residual"] == ["0", "0", "0"])
        check(r[k]["observation"]["phase_failure"])
    matched = []
    for k, z in r.items():
        if z["status"] == "possible":
            resynthesize(z)
            matched.append(k)
    return {
        "ranks": ranks,
        "profiles": data,
        "resynthesized": sorted(matched),
        "tests": {k: t["status"] for k, t in r.items()},
        "prediction": r["noise"]["observation"]["prediction"],
        "direct": r["direct"]["observation"]["prediction"],
        "law": table["library"]["aligned"][2]["new"][0],
    }


def run(folder, lean=False):
    from .alignment_figure import figure

    check(inputs() == archived())
    flow = workflow.run(FLOW)
    r = flow["results"]
    summary = validate(r)
    lab.write_file(folder / "alignment.json", lab.encode(flow))
    for name in inputs():
        lab.write_file(folder / f"{name}.json", lab.encode(r[name]))
    lab.write_file(folder / "controls.json", lab.encode(summary))
    lab.write_file(folder / "sources.svg", figure(r))
    for name in PROOFS:
        p = alignment_lean.certificate(r[name])
        lab.write_file(folder / f"{name}.lean", p)
        if lean:
            print(name, verify(p, theorem=THEOREM, also=alignment_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("folder", type=Path)
    cli.add_argument("--verify", action="store_true")
    args = cli.parse_args()
    run(args.folder, args.verify)
