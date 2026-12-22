"""Lean witnesses for measurement bounds, impossibility and polynomial actions."""

from fractions import Fraction as Q

import sympy as sp

from . import repair_fit as lp
from .feedback_models import unit
from .linear_family import readings
from .relation_lean import RelationProof
from .synthesis_lean import _real
from .waves_models import read
from .waves_predict import joint_rows
from .waves_structure import find_action, q, symbol

LEMMAS = tuple(
    "Waves." + s
    for s in ("aliasMode", "stencil", "twoGrids", "separate", "shear", "mass", "conserved")
)


def conflict(proof, rows, cert):
    w = lp.unpack(cert, len(rows))
    v, t = lp.interval(rows, w)
    proof.upper(rows, (Q(0),) * len(rows[0].row), {i: -a for i, a in w.items()}, t - v)
    proof.claim(f"{_real(t - v)} < 0", "norm_num")


def poly(x):
    return "(" + " + ".join(f"{_real(c)} * q^{d}" for (d,), c in sp.Poly(x, q).terms()) + ")"


def product(proof, p, outputs):
    n = p.size
    C = sp.Matrix([list(map(Q, r["representative"])) for r in outputs])
    K = symbol([C[:, i : i + n] for i in range(0, p.width, n)], p.terms)
    _, M, S = find_action(K)
    if M is None:
        return
    for i in range(n):
        for j in range(n):
            expr = " + ".join(f"{poly(M[i, k])} * {poly(K[k, j])}" for k in range(n))
            proof.claim(f"∀ q : ℝ, {expr} = {poly(S[i, j])}", "intro q\n  ring")
        minor = M[: i + 1, : i + 1].det(method="berkowitz").expand()
        proof.claim(f"∀ q : ℝ, 0 < q → 0 < {poly(minor)}", "intro q h\n  positivity")


def certificate(report):
    proof = RelationProof()
    p = read(report["input"])
    design, outputs = p.training()
    family = report["family"]
    for i, y in enumerate(outputs):
        rows = readings(design, y, p.error)
        item = family["outputs"][i]
        if "conflict" in item["fit"]:
            conflict(proof, rows, item["fit"]["conflict"])
            continue
        if not family["compatible"]:
            continue
        for j in range(p.width):
            g = unit(p.width, j)
            query = family["queries"][",".join(map(str, g))]
            if "bounds" in query:
                for sign, endpoint in zip((-1, 1), query["bounds"][i]["proof"], strict=True):
                    proof.upper(
                        rows,
                        tuple(sign * v for v in g),
                        lp.unpack(endpoint["dual"], len(rows)),
                        Q(endpoint["bound"]),
                    )
        facts = []
        for row in rows:
            terms = [
                f"{_real(a)} * {_real(x)}"
                for a, x in zip(row.row, item["representative"], strict=True)
                if a
            ]
            expr = " + ".join(terms) or "(0 : ℝ)"
            facts.append(f"|{expr} - {_real(row.residual)}| ≤ {_real(row.width)}")
        for k in range(0, len(facts), 4):
            proof.claim(" ∧\n  ".join(facts[k : k + 4]), "norm_num [abs_le]")
    if family["compatible"]:
        product(proof, p, family["outputs"])
    for pair in report["grid_conflicts"]:
        (x, a), (y, b) = [(v["value"], v["error"]) for v in pair["readings"]]
        proof.claim(
            f"∀ z : ℝ, |z-{_real(x)}| ≤ {_real(a)} → |z-{_real(y)}| ≤ {_real(b)} → False",
            "intro z u v\n  exact Waves.separate (by norm_num) u v",
        )
    if p.observed:
        for rows, t in zip(joint_rows(p), report["joint_first_steps"]["tests"], strict=True):
            if "conflict" in t["fit"]:
                conflict(proof, rows, t["fit"]["conflict"])
    return (
        "-- Compiled observation bounds, witnesses, first-step conflicts and action products.\n"
        "-- Assembly, search, forecast intervals and principal-minor expansion are external.\n"
        "import PhysicsCAS.Waves\n"
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {n}\n" for n in LEMMAS)
    )
