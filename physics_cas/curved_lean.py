"""Polynomial checks of the individual contributions to each chart equation."""

from dataclasses import dataclass

import sympy as sp

from .identities import Unresolved

THEOREM = "Generated.coupled"


@dataclass(frozen=True)
class Component:
    label: str
    denominator: sp.Expr
    numerators: tuple
    multipliers: tuple


def parts(system):
    for i, x in enumerate(system.axes):
        for j, y in enumerate(system.axes):
            yield f"metric({x},{y})", tuple(m[i, j] for m in system.metric_terms)
        yield f"maxwell({x})", system.maxwell_terms[i]
    yield "scalar", system.scalar_terms


def components(system, solution):
    yield from clear(parts(system), solution, system.axes)


def clear(rows, solution, axes):
    for label, terms in rows:
        fractions = [sp.cancel(t).as_numer_denom() for t in terms if t != 0]
        if not fractions:
            continue
        denom = sp.factor(sp.lcm([d for _, d in fractions]))
        nums = tuple(sp.factor(n * sp.cancel(denom / d)) for n, d in fractions)
        weights, remainder = solution.divide(sum(nums), axes)
        if remainder != 0:
            raise ArithmeticError("Ненулевой остаток " + label)
        yield Component(label, denom, nums, tuple(map(sp.factor, weights)))


def generate(run):
    return identities(run.parts, run.solution.relations)


def identities(checks, relations=()):
    used = set()

    def render(e):
        if e.is_Symbol:
            used.add(str(e))
            return "p_" + str(e)
        if e.is_Rational:
            return f"({e} : ℝ)"
        if e.is_Add or e.is_Mul:
            return "(" + (" + " if e.is_Add else " * ").join(render(f) for f in e.args) + ")"
        if e.is_Pow and e.exp.is_Integer and e.exp >= 0:
            return f"({render(e.base)} ^ {e.exp})"
        raise Unresolved("Для проверки в Lean нужны полиномы")

    claims = []
    proof = []
    for i, c in enumerate(checks):
        value = " + ".join(map(render, c.numerators))
        claims.append(f"-- {c.label}, cleared denominator {c.denominator}\n    {value} = 0")
        cert = " + ".join(f"{render(v)} * h{j}" for j, v in enumerate(c.multipliers) if v != 0)
        step = f"linear_combination {cert}" if cert else "ring1"
        proof.append(("  constructor\n  · " if i + 1 < len(checks) else "  ") + step)
    if not claims:
        raise ValueError("Нет нетривиальных компонент для проверки")
    hyps = [f"(h{i} : {render(v)} = 0)" for i, v in enumerate(relations)]
    if used:
        hyps.insert(0, "(" + " ".join("p_" + s for s in sorted(used)) + " : ℝ)")
    return f"""-- Sufficient polynomial identities in the selected chart after substitution.
-- Tensor construction, clearing denominators and elimination are external.
import PhysicsCAS

namespace Generated
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

theorem coupled
    {(chr(10) + "    ").join(hyps)} :
    {(" ∧" + chr(10) + "    ").join(claims)} := by
{chr(10).join(proof)}

end Generated
#print axioms {THEOREM}
"""
