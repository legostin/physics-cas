"""Certify bracket identities by evaluating the generated integrals on tangent probes."""

import sympy as sp

from .lean import POISSON_THEOREM, _parameters
from .model import RADIUS_CONSTRAINT, m, rho, v, vx, vy, x, y
from .poisson import H, raw_bracket


def _scalar(expr, refs):
    """Render expressions from exact scalars and trusted symbol references only."""
    if expr in refs:
        return refs[expr]
    if expr.is_Rational:
        return f"({expr})"
    if expr.is_Add or expr.is_Mul:
        op = " + " if expr.is_Add else " * "
        return "(" + op.join(_scalar(t, refs) for t in expr.args) + ")"
    if expr.is_Pow and expr.exp.is_Integer:
        term = f"({_scalar(expr.base, refs)} ^ {abs(expr.exp)})"
        return term if expr.exp > 0 else f"(1 / {term})"
    raise ValueError(f"Не удалось выразить в Lean число или полином {expr}")


def _probe_inputs(model):
    tangent = {
        x: ("L𝓭", "t1"),
        y: ("L𝓭", "t2"),
        v: ("velocityDim", "t3"),
        vx: ("velocityDim", "t3"),
        vy: ("velocityDim", "t4"),
        rho: ("L𝓭⁻¹", "(-rho^3 * (x*t1 + y*t2))"),
    }
    return " ".join(f"(probe {tangent[s][0]} {s} {tangent[s][1]})" for s in model.state)


def certificate(model, result, algebra):
    """Build separate pointwise statements, sharing the original Signal definitions."""
    values = {sp.Symbol(f"I{i}"): f for i, f in enumerate(result.invariants, 1)}
    refs = {s: str(s) for s in model.state} | {p: f"p_{p}" for p in model.parameters} | {m: "m"}
    to_lean = refs | {s: f"{s}.val" for s in values} | {H: "energy"}
    used = set().union(*(expr.free_symbols for expr in result.invariants))
    params = _parameters((m, *(p for p in model.parameters if p in used)))
    arguments = " ".join([_parameters((m, *model.parameters)), *map(str, model.state)])
    probes = _probe_inputs(model)
    definitions = [
        f"let {s} := sample fun t1 t2 t3 t4 => integral{i} {params} {probes}"
        for i, s in enumerate(values, 1)
    ]
    if algebra.hamiltonian is not None:
        definitions.append(f"let energy := {_scalar(algebra.hamiltonian, to_lean)}")
        values[H] = algebra.hamiltonian.xreplace(values)
    beta = _scalar(algebra.field, refs)
    checks = []
    for (i, j), rhs in algebra.brackets.items():
        delta = raw_bracket(model, values[i], values[j], algebra.field) - rhs.xreplace(values)
        checks.append((f"bracket m {beta} {i} {j} = {_scalar(rhs, to_lean)}", delta))
    if algebra.hamiltonian is not None:
        for j in algebra.generators:
            terms = []
            for i in values:
                if i == H or i == j:
                    continue
                coeff = algebra.hamiltonian.diff(i)
                if coeff:
                    terms.append(f"{_scalar(coeff, refs)} * bracket m {beta} {i} {j}")
            if terms:
                delta = raw_bracket(model, values[H], values[j], algebra.field)
                checks.append((" + ".join(terms) + " = 0", delta))
    if algebra.cyclic and algebra.cyclic["casimir_value"] is not None:
        lhs, rhs = algebra.cyclic["casimir"], algebra.cyclic["casimir_value"]
        checks.append(
            (f"{_scalar(lhs, to_lean)} = {_scalar(rhs, to_lean)}", (lhs - rhs).xreplace(values))
        )
    if not checks:
        return ""
    conditions = ["(hm : 0 < m)"]
    for i, factor in enumerate(algebra.nonzero, 1):
        conditions.append(f"(hne{i} : {_scalar(factor, refs)} ≠ 0)")
    if model.inverse_radius:
        conditions.append("(hr : rho ^ 2 * (x ^ 2 + y ^ 2) = 1)")
    rules = [
        "bracket",
        "sample",
        "probe",
        *(f"integral{i}" for i in range(len(result.invariants), 0, -1)),
        "param",
        "typed",
        "times",
        "plus",
        "scale",
        "zero_mul",
        "mul_zero",
        "one_mul",
        "mul_one",
        "add_zero",
        "zero_add",
    ]
    goals = " ∧\n    ".join(check for check, _ in checks)
    proofs = []
    for _, delta in checks:
        tactic = "field_simp <;> ring"
        if model.inverse_radius:
            num, den = sp.cancel(delta).as_numer_denom()
            quotient, _ = sp.div(num, RADIUS_CONSTRAINT, *model.state)
            if quotient:
                scale = _scalar(sp.factor(quotient / den), refs)
                tactic = f"linear_combination (norm := (field_simp <;> ring)) {scale} * hr"
        proofs.append(f"  · simp only [{', '.join(rules)}] <;> ({tactic})")
    steps = ["  dsimp only"]
    if len(checks) > 1:
        steps.append("  refine ⟨" + ", ".join(["?_"] * len(checks)) + "⟩")
    steps.extend(proofs)
    binders = "\n    ".join(definitions)
    body = "\n".join(steps)
    return f"""
namespace Generated
open PhysicsCAS.Phase
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false

-- Tangent derivatives of the same integrals as in conservation.
theorem poissonRelations ({arguments} : ℝ) {" ".join(conditions)} :
    {binders}
    {goals} := by
{body}

end Generated
#print axioms {POISSON_THEOREM}
"""
