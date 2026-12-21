"""Generate a conservation theorem for the final ODE, independent of the fit."""

from functools import reduce

import sympy as sp

from .expressions import symbols
from .identities import Flow, Unresolved


def generate(flow: Flow, integrals, guards=()):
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
    params = sorted(
        set().union(*(e.free_symbols for e in [*rates, *values, *nonzero])) - set(curves), key=str
    )
    # The parser already validates identifiers. Check the programmatic API too.
    if symbols(list(map(str, [*curves, *params]))) != (*curves, *params):
        raise ValueError("Недопустимый символ Lean")
    names = {q: f"q_{q}" for q in curves} | {p: f"p_{p}" for p in params}

    def render(expr, signal=False):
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
    # Recursive rendering can add guards for nested reciprocals.
    i = 0
    while i < len(nonzero):
        g = list(nonzero)[i]
        args.append(f"(hne{i} : ∀ u ∈ I, {render(g)} ≠ 0)")
        i += 1
    args.extend(equations)
    common = "plus, product, raised, constant, param, reciprocal, Nat.reduceSub, Nat.cast_ofNat"
    radial = ""
    if radius2 is not None:
        square = render(radius2, True)
        args.append(f"(hr : ∀ u ∈ I, q_r.value u ^ 2 = {render(radius2)})")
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

theorem conservation
    {sep.join(args)} :
    {(" ∧" + sep).join(goals)} := by
{radial}{chr(10).join(steps)}
  exact {result}

end Generated

#print axioms Generated.conservation
"""
