"""Proofs about all parameters of the retained affine cells and explicit collisions."""

from dataclasses import replace

import sympy as sp

from .joint_lean import witness
from .measure_lean import real


def side(run, cell, rule, left, low, high):
    """One side of a linear separation, including the old observations."""
    xs = [f"x{i}" for i in range(len(cell["box"]))]
    ys = {k: f"y{i}" for i, k in enumerate(rule["weights"])}
    constraints = []
    for x, (lo, hi) in zip(xs, cell["box"], strict=True):
        constraints.extend((f"{real(lo)} ≤ {x}", f"{x} ≤ {real(hi)}"))
    for k, value in ({k: real(v) for k, v in run.observed.items()} | ys).items():
        c, row, error = cell["signals"][k]
        f = " + ".join(
            [real(c)] + [f"{real(q)} * {x}" for q, x in zip(row, xs, strict=True) if q != "0"]
        )
        radius = real(sp.Rational(error) + run.probes[k].error)
        constraints.extend((f"{value} - {radius} ≤ {f}", f"{f} ≤ {value} + {radius}"))
    score = " + ".join(f"{real(w)} * {ys[k]}" for k, w in rule["weights"].items())
    end = f"{real(low)} ≤ {score}" if left else f"{score} ≤ {real(high)}"
    vs = " ".join([*xs, *ys.values()])
    return f"∀ {vs} : ℝ,\n    " + " →\n    ".join([*constraints, end])


def minimal(cuts):
    """A stronger necessary clause makes every strict superset redundant."""
    distinct = {frozenset(c["must_include_one_of"]): c for c in cuts}
    return [c for s, c in distinct.items() if not any(t < s for t in distinct)]


def generate(run, theorem):
    r = run.report
    if r["status"] not in ("PLANNED", "OVERLAP"):
        raise ValueError("Для проверки families нужен план или общий исход")
    decl = [
        """-- Conditional on the retained affine covers, instrument model and menu.
-- Each score bound quantifies over the full cell, including old readouts.
-- The cost bound uses necessary clauses from the displayed common outcomes.
import PhysicsCAS

namespace Generated
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
"""
    ]
    names = []

    def claim(goal, proof):
        i = len(names)
        names.append(f"claim{i}")
        decl.append(
            f"def claim{i} : Prop :=\n  {goal}\nprivate theorem check{i} : claim{i} := by\n  unfold claim{i}\n  {proof}\n"
        )

    future = [k for k in run.probes if k not in run.observed]
    robust = r.get("robustness", {})
    scale = sp.Rational(robust.get("unique_at", "1"))
    enlarged = replace(
        run,
        probes={
            k: replace(p, error=p.error * scale) if k in future else p
            for k, p in run.probes.items()
        },
    )
    decl.append(f"-- Separation with future tolerances multiplied by {scale}")
    for pair in r["pairs"]:
        for rule in pair["rules"]:
            decl.append("-- Score in " + ", ".join(rule["weights"]))
            pad = (scale - 1) * sum(
                abs(int(w)) * run.probes[k].error for k, w in rule["weights"].items()
            )
            a = sp.Rational(rule["scores"][0][0]) - pad
            b = sp.Rational(rule["scores"][1][1]) + pad
            for i, name in enumerate(pair["models"]):
                for idx in rule["cells"][i]:
                    decl.append(f"-- {name} cell {idx}")
                    cell = r["families"][name]["cells"][idx]
                    claim(side(enlarged, cell, rule, i == 0, a, b), "intros\n  linarith")
            claim(f"{real(b)} < {real(a)}", "norm_num")
    cuts = minimal(r["counterexamples"])

    def collision(cut, probes):
        decl.append("-- Common outcome for " + (", ".join(cut["readings"]) or "∅"))
        decl.append("-- Requires one of " + (", ".join(cut["must_include_one_of"]) or "∅"))
        for model, point in zip(cut["models"], cut["points"], strict=True):
            ctx = replace(run, report=r["families"][model], probes=probes)
            decl.append(f"-- {model} cell {point['cell']}")
            claims = witness(ctx, point, cut["readings"])
            claim(" ∧\n    ".join(claims) or "True", "norm_num")

    decl.append("-- Common outcomes at nominal tolerance")
    for cut in cuts:
        collision(cut, run.probes)
    if plan := r["plan"]:
        ps = {k: f"p{i}" for i, k in enumerate(future)}
        decl.append("-- Counts in menu order " + ", ".join(future))
        clauses = ["1 ≤ " + " + ".join(ps[k] for k in c["must_include_one_of"]) for c in cuts]
        total = " + ".join(f"{run.probes[k].cost} * {v}" for k, v in ps.items())
        end = f"{r['cost_floor']} ≤ {total}"
        goal = f"∀ {' '.join(ps.values())} : ℕ,\n    " + " →\n    ".join([*clauses, end])
        claim(goal, "intros\n  omega")
        cost = " + ".join(str(run.probes[k].cost) for k in plan["probes"])
        claim(f"{cost} = ({plan['cost']} : ℕ)", "norm_num")
        if scale > 1:
            decl.append(f"-- Competitors with future tolerances multiplied by {scale}")
            for hit in robust["challengers"]:
                keys = [k for k in future if k not in hit["readings"]]
                collision(hit | {"must_include_one_of": keys}, enlarged.probes)
                clauses.append("1 ≤ " + " + ".join(ps[k] for k in keys))
            chosen = " ∧ ".join(f"1 ≤ {ps[k]}" for k in plan["probes"])
            goal = f"∀ {' '.join(ps.values())} : ℕ,\n    " + " →\n    ".join(
                [*clauses, f"{total} ≤ {plan['cost']}", chosen]
            )
            claim(goal, "intros\n  omega")

    proofs = [f"check{i}" for i in range(len(names))]
    rhs = "⟨" + ", ".join(proofs) + "⟩"
    decl.append("theorem measurements : " + " ∧ ".join(names) + " :=\n  " + rhs)
    decl.append(f"\nend Generated\n#print axioms {theorem}\n")
    return "\n".join(decl)
