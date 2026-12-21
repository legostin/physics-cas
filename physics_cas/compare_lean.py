"""Positive Bernstein polynomials and threshold bounds on closed windows."""

from math import comb

import sympy as sp

THEOREM = "Generated.discrimination"


def num(n):
    return f"({n} : ℝ)"


def render(poly, axis):
    terms = []
    for (power,), coeff in sp.Poly(poly, axis, domain=sp.QQ).terms():
        term = num(coeff)
        if power:
            term += f" * x^{power}"
        terms.append(term)
    return "(" + " + ".join(terms) + ")"


def witness(coeffs, lo, hi):
    n = len(coeffs) - 1
    floor = min(coeffs)
    terms = [num(floor)]
    for i, b in enumerate(coeffs):
        if b > floor:
            c = (b - floor) * comb(n, i) / (hi - lo) ** n
            term = num(c)
            if i:
                term += f" * (x - {num(lo)})^{i}"
            if n - i:
                term += f" * ({num(hi)} - x)^{n - i}"
            terms.append(term)
    return " + ".join(terms)


def interval_theorem(i, window, axis):
    lo, hi = window.interval
    claims, proofs = [], []
    steps = [
        f"  have ha : 0 ≤ x - {num(lo)} := sub_nonneg.mpr hl",
        f"  have hb : 0 ≤ {num(hi)} - x := sub_nonneg.mpr hr",
    ]
    indices = {}
    for j, (poly, coeffs) in enumerate(window.polynomials.items()):
        h = indices[poly] = f"hp{j}"
        val = render(poly, axis)
        steps.append(f"  have {h} : 0 < {val} := by")
        if poly.is_Rational:
            steps.append("    norm_num")
        else:
            cert = witness(coeffs, lo, hi)
            steps.append(f"    rw [show {val} = {cert} by ring]")
            steps.append("    positivity")
        if poly in window.guards:
            claims.append(f"0 < {val}")
            proofs.append(f"exact {h}")
    seen = set()
    for b in window.bounds:
        n, d = b.numerator, b.denominator
        value = f"{render(n, axis)} / {render(d, axis)}"
        if b.above:
            claim = f"{num(b.barrier)} + {num(b.error)} < {value}"
            margin = sp.expand(n - (b.barrier + b.error) * d)
            rule = "lt_div_iff₀"
        else:
            claim = f"{value} < {num(b.barrier)} - {num(b.error)}"
            margin = sp.expand((b.barrier - b.error) * d - n)
            rule = "div_lt_iff₀"
        if claim in seen:
            continue
        seen.add(claim)
        claims.append(claim)
        proofs.append(f"apply ({rule} {indices[d]}).mpr\n    linarith only [{indices[margin]}]")
    steps.append("  refine ⟨" + ", ".join(["?_"] * len(claims)) + "⟩")
    steps.extend(f"  · {proof}" for proof in proofs)
    condition = f"(x : ℝ) (hl : {num(lo)} ≤ x) (hr : x ≤ {num(hi)})"
    conclusion = " ∧\n    ".join(claims)
    statement = f"∀ {condition},\n    {conclusion}"
    proof = f"private theorem reading{i} : {statement} := by\n  intro x hl hr\n"
    return statement, proof + "\n".join(steps)


def generate(run):
    if not run.plan:
        raise ValueError("Нет различимых пар для проверки")
    declarations, claims, proofs = [], [], []
    for i, window in enumerate(run.plan):
        statement, code = interval_theorem(i, window, run.axis)
        declarations.append(code)
        claims.append("(" + statement + ")")
        proofs.append(f"reading{i}")
    body = proofs[0] if len(proofs) == 1 else "⟨" + ", ".join(proofs) + "⟩"
    return f"""-- Closed-interval positivity and disjoint readout bounds.
-- Deriving these profiles and minimizing the number of readings are external.
import PhysicsCAS

namespace Generated
set_option maxHeartbeats 6000000
set_option maxRecDepth 4096
set_option linter.unusedVariables false

{(chr(10) * 2).join(declarations)}

theorem discrimination :
    {(" ∧" + chr(10) + "    ").join(claims)} :=
  {body}

end Generated
#print axioms {THEOREM}
"""
