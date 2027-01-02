"""Reproduce the jet search, finite survey and the archived general theorem."""

import argparse
import json
from pathlib import Path

import sympy as sp

from physics_cas import lab, prolong, prolong_lean, workflow
from physics_cas.copy_algebra import check
from physics_cas.lean import verify
from physics_cas.synthesis_lean import THEOREM

from .kernel import audit_record
from .prolong_inputs import CASES, FLOW, OUT, forms, load, recipe


def archived(row, name="spin"):
    if name == "point":
        return audit_record(
            row,
            "PhysicsCAS.CrossJets",
            "Cross.Series.point_rule",
            {
                "bytes": 20282244,
                "lines": 385092,
                "sha256": "644be56d347cd39ad1b98965945be3b911ea34db9eacdacf237661a7cffcdc8d",
            },
        )
    check(name == "spin")
    return audit_record(
        row,
        "PhysicsCAS.CrossSpin",
        "Cross.Series.degree_rule",
        {
            "bytes": 28309137,
            "lines": 547690,
            "sha256": "ab224850d7462f3ab945091e773180722daf1317862d13683cc09a33a838e04b",
        },
    )


def simple(row):
    """Identify the basis only after solving in all output coordinates."""
    indices = []
    for law in row["laws"]:
        w = law["weights"]
        check(set(w) <= {"0", "1"} and w.count("1") == 1)
        indices.append(row["tests"][w.index("1")])
    return sorted(indices)


def jet_example():
    """Check the point jet with stationary M and nonzero mixed derivative."""
    u, v = sp.symbols("u v")
    a, c, d, f = 1 + u, 1 + v, 1 - 2 * u, 2 - v
    p, m, q = a * d, sp.expand(a * f + c * d), c * f
    origin = {u: 0, v: 0}
    values = {
        "P_u": p.diff(u),
        "R_v": q.diff(v),
        "M": m,
        "M_u": m.diff(u),
        "M_v": m.diff(v),
        "M_uv": m.diff(u, v),
    }
    obs = {s: int(x.subs(origin)) for s, x in values.items()}
    check(obs == {"P_u": -1, "R_v": 1, "M": 3, "M_u": 0, "M_v": 0, "M_uv": -3})
    return {
        "a": str(a),
        "b": "0",
        "c": str(c),
        "d": str(d),
        "e": "0",
        "f": str(f),
        "M": str(m),
        "at_zero": obs,
    }


def possible_indices(r, s):
    """Which *individual* product coefficients can survive at first order?"""
    r, s = sorted((r, s))
    if r == s:
        return {0, r, r + s}
    h = s - r
    if r % h:
        return {r, s, h, 2 * r}
    return set(range(h, 2 * r + 1, h))


def grid(limit=7):
    survey = []
    for r in range(1, limit + 1):
        for s in range(1, limit + 1):
            first, mixed = [prolong.study(forms(r, s, order)) for order in (1, 2)]
            if r == s:
                interior = [f"p{i}" for i in range(1, r + s)]
                check(simple(first) == sorted(k for k in interior if k != f"p{r}"))
                check(simple(mixed) == sorted(interior))
            else:
                support = possible_indices(r, s)
                check(
                    simple(first) == sorted(f"p{i}" for i in range(r + s + 1) if i not in support)
                )
                check(simple(mixed) == ["1"])

            def record(z):
                return {k: z[k] for k in ("status", "rows", "monomials", "equation_rank")} | {
                    "zero": simple(z)
                }

            survey.append({"r": r, "s": s, "first": record(first), "second": record(mixed)})
    return {
        "model": "Plane-symmetric binary products with both extreme coefficients varying",
        "scope": "Finite reproduction, not an independent physical test or proof by induction",
        "square": limit,
        "records": survey,
        "point_counterexample": jet_example(),
    }


def run(folder, lean=False):
    check(FLOW.read_text() == recipe())
    for key in ("spin", "point"):
        archived(json.loads((OUT / f"{key}.json").read_text()), key)
    flow = workflow.run(FLOW)
    results = flow["results"]
    check(results.keys() == CASES.keys())
    for name, (_, data, status) in CASES.items():
        row = prolong.audit(results[name])
        check(data == load(name) and row["status"] == status)
        source = prolong_lean.certificate(row)
        if lean:
            print(name, verify(source, theorem=THEOREM, also=prolong_lean.LEMMAS), flush=True)
        lab.write_file(folder / (name + ".lean"), source)
        lab.write_file(folder / (name + ".json"), lab.encode(row))
    check(simple(results["first"]) == ["K", "N"])
    check(simple(results["mixed"]) == simple(results["third"]) == ["K", "M", "N"])
    check(results["cubic"]["power"] == 5)
    check(results["combine"]["laws"][0]["weights"] == ["0", "-1", "1", "0", "0", "0"])
    lab.write_file(folder / "prolong.json", lab.encode(flow))
    lab.write_file(folder / "grid.json", lab.encode(grid()))


if __name__ == "__main__":
    p = argparse.ArgumentParser()
    p.add_argument("folder", type=Path)
    p.add_argument("--verify", action="store_true")
    args = p.parse_args()
    run(args.folder, args.verify)
