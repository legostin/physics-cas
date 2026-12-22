"""Emit exact propagated solutions and a separate dictionary-free sign theorem."""

from fractions import Fraction as Q

import sympy as sp

from .repair_lean import compiled
from .synthesis_lean import _real
from .transport_diagnose import columns, observations, relaxed
from .transport_models import TIME, read

LEMMAS = tuple(
    "Transport." + s
    for s in ("mean", "sign", "right", "left", "clock", "deceleration", "ellipse", "reversal")
)


def polynomial(expr, params, var):
    parts = []
    deriv = []
    for (n, *powers), value in sp.Poly(expr, TIME, *params).terms():
        coef = _real(Q(value))
        if any(powers):
            coef = f"({coef} * z{powers.index(1)})"
        parts.append(f"{coef} * {var}^{n}" if n else coef)
        deriv.append(
            f"(((hasDerivAt_id' t).pow {n}).const_mul {coef})"
            if n
            else f"(hasDerivAt_const t {coef})"
        )
    proof = deriv[0]
    for h in deriv[1:]:
        proof = f"({proof}.add {h})"
    return " + ".join(parts), proof


def propagate(p, proof):
    z = " ".join(f"z{i}" for i in range(len(p.names)))
    for field, curve in p.states.items():
        expr, derivative = polynomial(curve, p.names, "x")
        rate, _ = polynomial(p.rates[field].xreplace(p.states), p.names, "t")
        at, _ = polynomial(curve, p.names, _real(p.origin))
        initial, _ = polynomial(curve.subs(TIME, p.origin), p.names, "t")
        proof.claim(
            f"∀ {z} t : ℝ, ({at} = {initial}) ∧\n  HasDerivAt (fun x : ℝ => {expr}) ({rate}) t",
            f"intro {z} t\n  constructor\n  · ring\n  · have h := {derivative}\n    convert h using 1\n    all_goals (norm_num [Pi.pow_apply]; try ring)",
        )


def reversal(proof, r):
    t = Q(r["a"])
    a, b, m, l, h, s = (_real(Q(r[k])) for k in ("a", "b", "cap", "lower", "upper", "sum"))
    z = _real(t / (2 + t))
    proof.claim(
        f"Transport.Reversal {a} {b} {m} {l} {h}",
        f"""apply Transport.reversal (s := {s}) <;> try norm_num
  have h := Real.sum_range_le_log_div (x := {z}) (by norm_num) (by norm_num) {r["terms"]}
  rw [show (1+{z})/(1-{z}) = 1+{a} by norm_num] at h
  norm_num [Finset.sum_range_succ] at h
  linarith""",
    )


def certificate(report):
    p = read(report["input"])
    contrasts = []
    reason = report.get("diagnosis")
    if reason and not reason["unrestricted"]:
        bands = relaxed(p, observations(p, report["input"]), reason["fields"])
        rows = [r for r in bands if r.name in reason["contrast"]]
        contrasts.append((rows, columns(rows), reason["trials"][-1]["conflict"]))
    proof = compiled(p, report, exclusions=True, contrasts=contrasts)
    propagate(p, proof)
    for pair in report.get("moments", {}).get("reversals", []):
        reversal(proof, pair)
    return (
        "-- Propagated trajectories, compiled bands and separating inequalities.\n"
        "-- Python checks row compilation, combinatorial coverage and the general moment scan.\n"
        "import PhysicsCAS.Transport\n"
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {n}\n" for n in LEMMAS)
    )
