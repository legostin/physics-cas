"""Certify rational trial waves and sufficient matrix inequalities after compilation."""

import sympy as sp

from .causality import build
from .causality_cone import system_shift
from .causality_radial import profile, r
from .causality_symbol import blocks, check, curl
from .synthesis_lean import Proof, _linear, _real

LEMMAS = tuple(
    "Causality." + k
    for k in (
        "trial",
        "scaledTrial",
        "lower",
        "slope",
        "circle",
        "path",
        "cauchy",
        "fibre",
        "realization",
    )
)


def form(matrix, x):
    terms = []
    for (i, j), val in sorted(matrix.todok().items()):
        if i <= j and x[i] and x[j]:
            terms.append(f"{_real(val if i == j else 2 * val)} * {x[i]} * {x[j]}")
    return " + ".join(terms) or "(0 : ℝ)"


def gram(proof, M, strict):
    """Check a lower bound by completing rational squares."""
    n = M.rows
    z = [f"z{i}" for i in range(n)]
    args = " ".join(z)
    lower = 1 / M.inv().trace() if strict else 0
    terms = []
    B = M - lower * sp.eye(n)
    for i in range(n):
        c = B[i, i]
        if not c:
            check(B.row(i).is_zero_matrix)
            continue
        check(c > 0)
        row = B.row(i) / c
        terms.append(f"{_real(c)} * ({_linear(row)})^2")
        B = B - c * row.T * row
    check(B.is_zero_matrix)
    squares = " + ".join(terms) or "(0 : ℝ)"
    left = f"{_real(lower)} * (" + " + ".join(k + "^2" for k in z) + ")" if strict else "(0 : ℝ)"
    right = form(M, z)
    steps = f"intro {args}\n  apply sub_nonneg.mp\n  rw [show ({right}) - ({left}) = {squares} by ring]\n  "
    proof.claim(
        f"∀ {args} : ℝ, {left} ≤ {right}",
        steps + "positivity" if terms else f"intro {args}\n  apply le_of_eq\n  ring",
    )


def outside(proof, sys, w):
    n = sp.Matrix(list(map(sp.Rational, w["normal"])))
    a = sp.Matrix(list(map(sp.Rational, w["amplitude"])))
    norm = " + ".join(f"{_real(x)}^2" for x in n)
    x = [_real(v) if v else None for v in a]
    for row in blocks(curl(n), sys.m).tolist():
        terms = [f"{_real(c)}*{z}" for c, z in zip(row, x, strict=False) if c and z]
        x.append("(" + " + ".join(terms) + ")" if terms else None)
    value = _real(w["value"])
    proof.claim(f"{norm} = 1 ∧ {form(sys.hessian, x)} = {value} ∧ {value} < 0", "norm_num")
    gram(proof, sys.K, True)


def at(expr, point):
    vals = []
    for p in expr.as_numer_denom():
        vals.append(
            "("
            + " + ".join(f"{_real(c)}*{_real(point)}^{k}" for (k,), c in sp.Poly(p, r).terms())
            + ")"
        )
    return " / ".join(vals)


def certificate(report):
    proof = Proof()
    if "radial" in report:
        lapse, flux, slope, _ = profile(report["input"]["radial"])
        for row in report["radial"]["open_cells"]:
            if row["status"] == "nonstatic":
                continue
            t = sp.Rational(row["sample"])
            rel = {"excluded": "<", "passes": ">", "rigid": "="}[row["status"]]
            goal = f"0 < {_real(t)} ∧ 0 < {at(lapse, t)} ∧ {at(slope, t)} {rel} 0"
            match row["source"]:
                case "vacuum":
                    goal += f" ∧ {at(flux, t)} = 0"
                case "magnetic":
                    goal += f" ∧ {at(slope, t)} < {at(flux, t)}"
                case "energy_excluded":
                    goal += f" ∧ ({at(flux, t)} ≤ 0 ∨ {at(flux, t)} ≤ {at(slope, t)})"
            if "angular_squared_at_least" in row:
                bound = _real(row["angular_squared_at_least"])
                goal += f" ∧ 0 < {at(flux, t)} ∧ 1 ≤ {bound} ∧ (1-{bound})*({at(flux, t)}) = {at(slope, t)}"
            proof.claim(goal, "norm_num")
        check(proof.claims, "Нет статических интервалов")
    else:
        sys, _ = build(report["input"])
        cone = report["cone"]
        if "uniform" in report:
            from . import hidden, hidden_lean

            _, space, _, sample = hidden.run(report["input"]["hidden"])
            hidden_lean.uniform(proof, space, sample, report["uniform"])
        elif "witness" in cone:
            outside(proof, sys, cone["witness"])
        elif "multiplier" in cone:
            weights = sp.Matrix(
                [[sp.Rational(v) for v in row] for row in cone["multiplier"]["weights"]]
            )
            gram(proof, weights, True)
            gram(proof, sys.hessian - system_shift(weights, sys.dim, sys.J.rows // sys.m), False)
        else:
            raise ValueError(
                "Для Lean нужна отрицательная проба, матричная оценка или статическая область"
            )
    return (
        "-- Compiled matrix inequalities or radial samples. Geometry and root isolation are external.\n"
        "import PhysicsCAS.Causality\n"
        + proof.finish().split("import PhysicsCAS\n", 1)[1]
        + "".join(f"#print axioms {k}\n" for k in LEMMAS)
    )
