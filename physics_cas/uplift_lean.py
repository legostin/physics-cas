"""Certificates for the compiled equations. Geometry and construction of rows are external."""

import sympy as sp

from .channels_lean import render
from .synthesis_lean import Proof, _dual, _linear, _real
from .uplift_system import check, dot, linear, matrix, polarizations, read, vector

LEMMAS = tuple(
    "Uplift." + k
    for k in (
        "dimension",
        "gram",
        "normBound",
        "polar",
        "cubic",
        "gauge",
        "single",
        "freeze",
        "cone",
        "necessary",
        "exclude",
        "threshold",
        "magnetic",
    )
)


def patch(proof, row):
    q, lam = map(_real, (row["q"], row["lambda"]))
    if row["status"] == "circle_witness":
        proof.claim(
            f"∀ x : ℝ, 0 < x → 0 < Uplift.lapse {q} {lam} x → {lam} < {q}*x^4",
            "intro x hx hp\n  exact Uplift.threshold (by norm_num) (by norm_num) hx hp",
        )
    else:
        x = _real(row["point"])
        s = f"({q}*{x}^4)"
        proof.claim(
            f"0 < {x} ∧ {x} < 1/2 ∧ 0 < Uplift.lapse {q} {lam} {x} ∧\n    "
            f"∀ d : ℝ, 1 ≤ d → d*(3*{lam}) ≤ (d+2)*{s} → False",
            "refine ⟨by norm_num, by norm_num, by norm_num [Uplift.lapse], ?_⟩\n  intro d hd h\n  "
            "exact Uplift.exclude hd (by norm_num) (by norm_num) h",
        )


def equations(rows):
    n = len(rows[0].row)
    names = " ".join(f"z{i}" for i in range(n))
    intro = "intro " + " ".join([names, *(f"h{i}" for i in range(len(rows)))]).strip()
    header = f"∀ {names} : ℝ, " if n else ""
    header += "".join(f"({_linear(eq.row)} = {_real(eq.rhs)}) →\n    " for eq in rows)
    return header, intro


def uniqueness(proof, rows, answer):
    inv = matrix(rows)[:, :-1].inv()
    header, intro = equations(rows)
    goal = " ∧ ".join(f"z{i} = {_real(v)}" for i, v in enumerate(answer))
    proofs = [_dual(w) for w in inv.tolist()]
    if len(proofs) > 1:
        steps = "refine ⟨" + ", ".join(["?_"] * len(proofs)) + "⟩\n  · " + "\n  · ".join(proofs)
    else:
        steps = proofs[0]
    proof.claim(header + goal, intro + "\n  " + steps)


def action(proof, spec, data):
    r, _ = read(spec)
    full = r.system(polarizations(r.n))
    if "contradiction" in data:
        indices = list(map(int, data["contradiction"]))
        header, intro = equations([full[i] for i in indices])
        weights = [sp.Rational(w) for w in data["contradiction"].values()]
        proof.claim(header + "(0 : ℝ) = 1", intro + "\n  " + _dual(weights))
        return
    if data.get("reason") == "kinetic":
        # Electric projection on the twist. Stress minus radius fixes its norm.
        v = tuple(dot(b, r.twist) for b in r.basis)
        check(any(v))
        p = tuple(a if i % 2 == 0 else -a for i, a in enumerate(r.twist))
        stress, radius = r.evaluate(p, einstein_only=True)
        header, intro = equations([stress, radius])
        quadratic = tuple(
            (2 if i != j else 1) * v[i] * v[j] for i, j in (a for a in r.slots if len(a) == 2)
        )
        proof.claim(f"0 < {_real(dot(v, v))}", "norm_num")
        proof.claim(header + _linear(quadratic) + " ≤ 0", intro + "\n  linarith")
        return
    answer, _ = linear(full)
    coords = sp.symbols(f"p0:{2 * r.n}")
    names = " ".join(f"z{i}" for i in range(len(coords)))
    for eq in r.evaluate(coords):
        terms = [
            f"{_real(v)}*{render(t, coords)}"
            for t, v in zip(eq.row, answer, strict=True)
            if v and t
        ]
        proof.claim(
            f"∀ {names} : ℝ, " + (" + ".join(terms) or "0") + " = " + render(eq.rhs, coords),
            "intro " + names + "\n  ring",
        )
    plan = data["design"]
    if plan["complete"] and len(answer) <= 16:
        points = [vector(p, 2 * r.n) for p in spec.get("train", []) + plan["added"]]
        rows = r.system(points)
        uniqueness(proof, [rows[i] for i in plan["minor"]["rows"]], answer)


def certificate(report):
    proof = Proof()
    if "patches" in report:
        for row in report["patches"].values():
            patch(proof, row)
    else:
        action(proof, report["input"], report["reduction"])
    return (
        "-- Identities for reduced equations. The geometry and sampling algorithm are external.\n"
        "-- Finite design uniqueness is included for complete systems of up to 16 unknowns.\n"
        "import PhysicsCAS.Uplift\n"
        + proof.finish().split("import PhysicsCAS\n", 1)[1]
        + "".join(f"#print axioms {name}\n" for name in LEMMAS)
    )
