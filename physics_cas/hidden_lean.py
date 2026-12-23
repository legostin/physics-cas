"""Certify the compiled probe system and scalar all-direction bounds."""

import sympy as sp

from . import hidden
from .atlas_lean import product
from .causality_lean import gram
from .causality_symbol import check
from .hidden_bound import decomposition
from .synthesis_lean import Proof, _dual, _real
from .uplift_lean import equations, uniqueness
from .uplift_system import Equation, matrix

LEMMAS = tuple(
    "Hidden." + name
    for name in ("midpoint", "scale", "ray", "threshold", "absorb", "cone", "energy")
)


def uniform(proof, space, weights, data):
    A, H, D, lam, alpha, beta = decomposition(space, weights)
    for M in (A, lam * sp.eye(2) - A, H - alpha * D, beta * D - H):
        gram(proof, M, False)
    r = _real(data["norm_squared"])
    a, b, l = map(_real, (alpha, beta, lam))
    lead = f"(1 + {b}*{r}^2)"
    d = f"({a} - 4*{b}^2*{r}^2)"
    c = f"(1 - 4*{b}*{l}*{r}^4 - 6*{lead}*{l}*{r}^2)"
    goals = [
        f"0 < {r}",
        f"0 < {l}",
        f"{l} < {a}",
        f"{a} ≤ {b}",
        f"{l}*(14*{lead}*{r}^2 + 44*{b}*{r}^4) < 1",
        f"0 < {d}",
        f"0 < {c}",
        f"{l}*{lead}^2 < {d}*{c}",
    ]
    proof.claim(" ∧\n    ".join(goals), "norm_num")


def certificate(report):
    proof = Proof()
    _, space, rows, sample = hidden.run(report["input"])
    fit = report["fit"]
    check(len(space.modes) <= 20 and len(rows) <= 60, "Для Lean нужно до 20 мод и 60 наблюдений")
    if fit["status"] == "conflict":
        used = {row.kind: row for row in rows}
        w = fit["weights"]
        header, intro = equations([used[k] for k in w])
        proof.claim(
            header + "(0 : ℝ) = 1", intro + "\n  " + _dual(list(map(sp.Rational, w.values())))
        )
    elif space.modes:
        for p in fit["plan"]:
            rows.append(
                Equation("plan", tuple(map(sp.Rational, p["weights"])), sp.Rational(p["offset"]))
            )
        idx = matrix(rows)[:, :-1].T.rref()[1]
        independent = [rows[i] for i in idx]
        check(len(independent) == len(space.modes))
        uniqueness(proof, independent, list(map(sp.Rational, fit["offset"])))
        if fit["plan"]:
            inv = matrix(independent)[:, :-1].inv()
            # An arbitrary right-hand side is recoverable: verify the inverse.
            M = matrix(independent)[:, :-1]
            goals = [
                f"{product(inv.row(i), M.col(j))} = {_real(int(i == j))}"
                for i in range(M.rows)
                for j in range(M.cols)
            ]
            proof.claim(" ∧\n    ".join(goals), "norm_num")
        if "uniform" in report:
            uniform(proof, space, sample, report["uniform"])
    check(proof.claims, "Для экспорта нужна ненулевая мода или противоречие")
    return (
        "-- Compiled linear systems and sufficient bounds. Field reduction is external.\n"
        "import PhysicsCAS.Hidden\n"
        + proof.finish().split("import PhysicsCAS\n", 1)[1]
        + "".join(f"#print axioms {k}\n" for k in LEMMAS)
    )
