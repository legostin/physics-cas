"""Generate a conservation theorem for the final ODE, independent of the fit."""

from functools import reduce

import sympy as sp

from .expressions import symbols
from .identities import Flow, Unresolved


def _variation(action, rates):
    """Pointwise differential and off-shell Euler identities for arbitrary curves."""
    state = action.state
    tangent = tuple(sp.Dummy("d") for _ in state.variables)
    tangents = {s: f"(q_{q}.rate u)" for s, q in zip(tangent, state.variables)}

    def compact(e):
        e = sp.factor_terms(e)
        return e if state.radius2 is None else state._radical(e, sp.Symbol("r"))

    gradient = list(map(compact, action.gradient))
    momenta = list(map(compact, action.momentum))
    differential = sum(t * c for t, c in zip(tangent, [*gradient, *momenta]))
    checks = [(compact(action.lagrangian), differential, None)]
    jac = action.momentum.jacobian(state.variables)
    for i, p in enumerate(momenta):
        row = tuple(compact(jac[i, j]) for j in range(len(tangent)))
        rhs = gradient[i] + sum(m * (d - a) for m, d, a in zip(row, tangent, rates))
        checks.append((p, rhs, (gradient[i], row)))
    return tangents, checks


def generate(flow: Flow, integrals, guards=(), action=None):
    """Render validated expressions only. Never interpolate model source into Lean."""
    if not integrals:
        raise ValueError("Нет интегралов для доказательства")
    variables = flow.state.variables
    radius2 = flow.state.radius2
    radius = sp.Symbol("r")
    curves = variables + ((radius,) if radius2 is not None else ())
    rates = [flow.state.compact(e) for e in flow.rates]
    values = [flow.state.compact(e) for e in integrals]
    nonzero = {}
    for g in guards:
        value = flow.state.compact(g)
        nonzero[value.base if value.is_Pow else value] = None
    if radius2 is not None:
        nonzero[radius] = None
    tangents, checks = _variation(action, rates) if action else ({}, [])
    expressions = [*rates, *values, *nonzero, *(e for pair in checks for e in pair[:2])]
    params = sorted(
        set().union(*(e.free_symbols for e in expressions)) - set(curves) - set(tangents), key=str
    )
    # The parser already validates identifiers. Check the programmatic API too.
    if symbols(list(map(str, [*curves, *params]))) != (*curves, *params):
        raise ValueError("Недопустимый символ Lean")
    names = {q: f"q_{q}" for q in curves} | {p: f"p_{p}" for p in params}

    def render(expr, signal=False):
        if expr in tangents:
            return tangents[expr]
        if expr in names:
            name = names[expr]
            if expr in curves:
                return name if signal else f"({name}.value u)"
            return f"(constant {name})" if signal else name
        if expr.is_Rational:
            return f"(constant ({expr}))" if signal else f"({expr} : ℝ)"
        if expr.is_Add or expr.is_Mul:
            op = ("plus" if expr.is_Add else "product") if signal else ("+" if expr.is_Add else "*")

            def join(a, b):
                return f"({op} {a} {b})" if signal else f"({a} {op} {b})"

            return reduce(join, (render(a, signal) for a in expr.args))
        if expr.is_Pow and expr.exp.is_Integer:
            base = render(expr.base, signal)
            power = abs(int(expr.exp))
            if expr.exp < 0:
                nonzero.setdefault(expr.base, None)
                i = list(nonzero).index(expr.base)
                base = f"(reciprocal {base} hne{i})" if signal else f"({base}⁻¹)"
            if power == 1:
                return base
            return f"(raised {base} {power})" if signal else f"({base} ^ {power})"
        raise Unresolved("Lean поддерживает только рациональные выражения и заданный радиус")

    args = []
    if params:
        args.append(f"({' '.join(names[p] for p in params)} : ℝ)")
    args += [
        "(ho : IsOpen I)",
        "(hc : IsPreconnected I)",
        f"({' '.join(names[q] for q in curves)} : Curve I)",
    ]
    equations = [f"(h_{q} : ∀ u ∈ I, q_{q}.rate u = {render(e)})" for q, e in zip(variables, rates)]
    bodies = [render(e, True) for e in values]
    # A conserved expression can require the radius identity itself, e.g.
    # d(z-r)/dt = 1 - (x²+y²)/r². Give Lean an explicit multiplier.
    multiples = {}
    if radius2 is not None:
        radial_rate = (
            sum(q * rate for q, rate in zip(variables, rates) if q in radius2.free_symbols) / radius
        )
        for j, value in enumerate(values, 1):
            derivative = sp.cancel(
                sum(value.diff(q) * rate for q, rate in zip(curves, (*rates, radial_rate)))
            )
            if derivative == 0:
                continue
            numerator, denominator = derivative.as_numer_denom()
            quotient, remainder = sp.div(numerator, radius**2 - radius2, radius)
            if remainder != 0:
                raise ArithmeticError("Не найден множитель радиального тождества")
            multiples[j] = render(sp.factor(quotient / denominator))
    identities = []
    for body, rhs, parts in checks:
        multiple = None
        if radius2 is not None:
            ds = list(tangents)
            dr = sum(q * d for q, d in zip(variables, ds) if q in radius2.free_symbols) / radius
            residual = sp.cancel(sum(body.diff(q) * d for q, d in zip(curves, (*ds, dr))) - rhs)
            if residual != 0:
                num, den = residual.as_numer_denom()
                quotient, remainder = sp.div(num, radius**2 - radius2, radius)
                if remainder != 0:
                    raise ArithmeticError("Тождество действия не сводится к равенству радиуса")
                multiple = render(sp.factor(quotient / den))
        # Keep the explicit force and the Jacobian in the theorem statement
        # even when SymPy simplifies some terms to the same expression.
        if parts is not None:
            gradient, row = parts
            pieces = [render(gradient)]
            for coefficient, speed, rate in zip(row, tangents.values(), rates):
                if coefficient != 0:
                    pieces.append(f"{render(coefficient)} * ({speed} - {render(rate)})")
            right = " + ".join(pieces)
        else:
            right = render(rhs)
        identities.append((f"{render(body, True)}.rate u = {right}", multiple))
    # Recursive rendering can add guards for nested reciprocals.
    i = 0
    while i < len(nonzero):
        g = list(nonzero)[i]
        args.append(f"(hne{i} : ∀ u ∈ I, {render(g)} ≠ 0)")
        i += 1
    arbitrary = [
        a
        for a in args
        if not a.startswith("(hc ") and (radius2 is not None or not a.startswith("(ho "))
    ]
    args.extend(equations)
    common = "plus, product, raised, constant, param, reciprocal, Nat.reduceSub, Nat.cast_ofNat"
    radial = ""
    if radius2 is not None:
        square = render(radius2, True)
        args.append(f"(hr : ∀ u ∈ I, q_r.value u ^ 2 = {render(radius2)})")
        arbitrary.append(args[-1])
        idx = list(nonzero).index(radius)
        axes = sorted(radius2.free_symbols, key=str)
        dot = " + ".join(f"q_{q}.value u * q_{q}.rate u" for q in axes)
        radial = f"""  have radial : ∀ u ∈ I, q_r.rate u = ({dot}) / q_r.value u := by
    intro u hu
    have hd := rate_eq (raised q_r 2) {square} ho hr hu
    simp only [{common}] at hd
    apply (eq_div_iff (hne{idx} u hu)).2
    linear_combination hd / 2
"""
    args.append("{s t : ℝ} (hs : s ∈ I) (ht : t ∈ I)")
    sep = "\n    "
    variation = ""
    audit = ""
    if identities:
        arbitrary.append("{u : ℝ} (hu : u ∈ I)" if radius2 is not None or nonzero else "{u : ℝ}")
        claims = []
        verifications = []
        ne = "".join(f"  have nz{i} := hne{i} u hu\n" for i in range(len(nonzero)))
        simp = "simp only [" + common + (", radial u hu" if radius2 is not None else "") + "]"
        for i, (statement, multiple) in enumerate(identities):
            claims.append(statement)
            tactics = f"lab_discharge (try {simp})"
            if multiple:
                tactics = f"{simp}\n    linear_combination (norm := (field_simp <;> ring)) {multiple} * hr u hu"
            verifications.append(f"  have v{i} : {statement} := by\n    {tactics}")
        names = ", ".join(f"v{i}" for i in range(len(claims)))
        variation = f"""-- Arbitrary differentiable curves. No equations of motion are assumed here.
-- First dL, then dp/dt = L_q + (dp/d(q,v)) · ((q',v') - (v,f)).
theorem variation
    {sep.join(arbitrary)} :
    {(" ∧" + sep).join(claims)} := by
{radial}{ne}{chr(10).join(verifications)}
  exact ⟨{names}⟩

"""
        audit = "\n#print axioms Generated.variation"
    goals, steps, results = [], [], []
    for j, body in enumerate(bodies, 1):
        goal = f"{body}.value s = {body}.value t"
        goals.append(goal)
        rules = (["radial u hu"] if radius2 is not None else []) + [
            f"h_{q} u hu" for q in variables
        ]
        ne = "".join(f"    have nz{i} := hne{i} u hu\n" for i in range(len(nonzero)))
        simp = f"simp only [{common}, {', '.join(rules)}]"
        close = f"lab_discharge {simp}"
        if j in multiples:
            close = f"{simp}\n    linear_combination (norm := (field_simp <;> ring)) {multiples[j]} * hr u hu"
        steps.append(f"""  have c{j} : {goal} := by
    apply Signal.conserved {body} ho hc _ hs ht
    intro u hu
{ne}    {close}""")
        results.append(f"c{j}")
    result = "⟨" + ", ".join(results) + "⟩" if len(results) > 1 else results[0]
    return f"""-- Generated for the final ODE in normalized coordinates.
-- This theorem does not certify the metric, parameter fit or independence.
import PhysicsCAS.Lab
open PhysicsCAS PhysicsCAS.Signal PhysicsCAS.Lab
namespace Generated
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
variable {{I : Set ℝ}}

{variation}theorem conservation
    {sep.join(args)} :
    {(" ∧" + sep).join(goals)} := by
{radial}{chr(10).join(steps)}
  exact {result}

end Generated

#print axioms Generated.conservation{audit}
"""
