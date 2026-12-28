"""Reproduce 082 and check each orbit by direct Laurent expansion."""

import argparse
from fractions import Fraction as Q
from itertools import product
from pathlib import Path

from physics_cas import lab, shield, shield_lean, workflow
from physics_cas.lean import verify
from physics_cas.shield_modes import check
from physics_cas.synthesis_lean import THEOREM

from .shield_audit import test
from .shield_inputs import FLOW, PAIRS, inputs, load, recipe

KEYS = [
    "one",
    "simple",
    "triple",
    "trial",
    "extra",
    "two",
    "five",
    "eight",
    "thirteen",
    "eighteen",
    "twentyfive",
    "thirtytwo",
    "fortyone",
    "fifty",
    "sixtyone",
    "skew",
    "reverse",
    "fivecap",
    "skewcap",
    "weak",
    "negative",
    "last",
    "twin",
    "under",
    "early",
    "unequal",
    "missing",
    "phase",
    "common",
    "scaled",
]
PROOFS = [
    "one",
    "simple",
    "triple",
    "two",
    "five",
    "eight",
    "skew",
    "reverse",
    "thirteen",
    "sixtyone",
    "fivecap",
    "twin",
    "under",
    "unequal",
]


def demand(r):
    c = r["clock"]
    z = r["input"]["probe"]
    a, b, d = [z["data"]["contrasts"][i] for i in z["turn"]]
    check(a[-1] == b[-1] == d[-1] and [a[-2], b[-2], d[-2]] == [-1, 1, -1])
    bounds = []
    for before, after in ((a, b), (b, d)):
        x = Q(after[0]) - Q(before[0])
        w = Q(after[1]) + Q(before[1])
        check(x > w)
        bounds.append((x - w, x + w))
    g, h = Q(b[2]) - Q(a[2]), Q(b[2]) - Q(d[2])
    lower = min((x * h + y * g) / (x + y) for x, y in product(*bounds))
    beta = 2 * lower / bounds[0][1] / bounds[1][1]
    check(beta == Q(c["turn"]["curvature"]))
    top = Q(z["gain"]) * Q(z["fraction"]) * max(map(abs, map(Q, r["response"]["profile"]["clock"])))
    y = beta / top
    check(top == Q(c["energy"]) and y == Q(c["demand"]) and y > 1)
    n2 = Q(c["mixed_squared_upper"])
    if not n2:
        check(c["status"] == "refuted" and "ratio_lower" not in c)
    else:
        L = Q(c["ratio_lower"])
        f = lambda v: 1 + n2 * (v - 1 / v) ** 2 / 4
        check(L >= 1 and f(L) <= y * y < f(L + Q("1e-22")))
        if "ratio" in z:
            check((f(Q(z["ratio"])) < y * y) == (c["status"] == "refuted"))
    return c


def validate(results):
    raw, cases, changes = inputs()
    check(list(raw | cases | changes) == KEYS and FLOW.read_text() == recipe())
    for k, v in (raw | cases | changes).items():
        check(load(k) == v)
    geometry = results["forces"]["input"]["geometry"]
    check(
        geometry
        == results["source"]["input"]["geometry"]
        == results["seed"]["input"]["source"]["geometry"]
    )
    stats = {}
    tests = {}
    rows = []
    for k in KEYS:
        r = results[k]
        check(r["format"] == shield.FORMAT)
        stats[k] = test(r)
        if "clock" in r:
            tests[k] = demand(r)
        if k in cases:
            check(r["input"]["geometry"] == geometry)
            check(r["response"]["modes"] == [[1, -1], [1, 1]])
    for d, k in enumerate(PAIRS, 1):
        z = results[k]["test"]
        n = ((d + 1) ** 2 + 1) // 2
        check(z["degree"] == z["through"] == d and z["copies"] == n and z["sharp"])
        check(z["first"]["order"] == d + 1)
        rows.append(
            {
                "name": k,
                "order": d,
                "copies": n,
                "scheme": z["scheme"],
                "count": len(z["solutions"]),
                "first": z["first"]["order"],
                "mass": results[k]["mass"],
                "ratio_lower": tests[k].get("ratio_lower"),
                "clock": tests[k]["status"],
            }
        )
    check(
        results["eight"]["test"]["solutions"]
        == [results[k]["test"]["scheme"] for k in ("eight", "skew", "reverse")]
    )
    check([stats[k]["mass_rank"] for k in ("eight", "skew", "reverse")] == [1, 2, 2])
    check(tests["five"]["mixed_squared_upper"] == "16/25")
    check(Q(tests["five"]["ratio_lower"]) > Q("40.05"))
    check(tests["fivecap"]["status"] == "refuted" and tests["skewcap"]["status"] == "unresolved")
    check(Q(tests["eight"]["diagonal_fraction"]) > Q(".16"))
    check(results["simple"]["test"] == results["early"]["test"] == results["eight"]["test"])
    check(results["triple"]["test"]["copies"] == 12 and results["triple"]["test"]["sharp"])
    failures = {}
    for k in ("unequal", "phase", "missing", "common"):
        z = results[k]["test"]
        check(z["through"] == 0 and z["status"] == "exposed")
        failures[k] = z["first"]
    check(Q(failures["unequal"]["mean_coefficient"][0]) == Q(-1, 16000002))
    check(results["scaled"]["test"]["through"] == 3)
    return {
        "examples": stats,
        "frontier": rows,
        "clock_tests": tests,
        "loss_of_symmetry": failures,
        "monomials": sum(v["monomials"] for v in stats.values()),
        "differences": sum(v["differences"] for v in stats.values()),
    }


def run(folder, lean=False):
    from .shield_figure import figure

    flow = workflow.run(FLOW)
    results = flow["results"]
    z = validate(results)
    lab.write_file(folder / "shield.json", lab.encode(flow))
    lab.write_file(folder / "controls.json", lab.encode(z))
    lab.write_file(folder / "copies.svg", figure(results, z))
    for k in KEYS:
        lab.write_file(folder / f"{k}.json", lab.encode(results[k]))
    for k in PROOFS:
        proof = shield_lean.certificate(results[k])
        lab.write_file(folder / f"{k}.lean", proof)
        if lean:
            print(k, verify(proof, theorem=THEOREM, also=shield_lean.LEMMAS), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    a = p.parse_args()
    run(a.folder, a.verify)
