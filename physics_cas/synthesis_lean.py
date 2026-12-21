"""Lean certificates for the rational observation problem, after compilation."""

from .bands import Unbounded, dot, scale, unit

THEOREM = "Generated.constraints"


def _real(x):
    return f"({x} : ℝ)"


def _linear(row):
    return " + ".join(f"{_real(c)} * z{i}" for i, c in enumerate(row) if c) or "(0 : ℝ)"


def _dual(weights):
    terms = [f"{_real(w)} * h{i}" for i, w in enumerate(weights) if w]
    return "linear_combination " + " + ".join(terms) if terms else "norm_num"


class Proof:
    def __init__(self):
        self.blocks = []
        self.claims = []

    def use(self, region):
        self.region = region
        self.z = " ".join(f"z{i}" for i in range(region.size))
        self.domain = f"domain{len(self.blocks)}"
        self.assumption = f"{self.domain} {self.z}"
        constraints = [f"{_linear(h.row)} ≤ {_real(h.rhs)}" for h in region.rows]
        joined = " ∧\n    ".join(constraints) or "True"
        self.blocks.append(f"def {self.domain} ({self.z} : ℝ) : Prop :=\n    {joined}")
        names = ", ".join(f"h{i}" for i in range(len(constraints)))
        self.unpack = f"rcases h with ⟨{names}⟩" if names else "clear h"

    def claim(self, goal, steps):
        j = len(self.claims)
        self.claims.append(f"claim{j}")
        self.blocks.append(
            f"def claim{j} : Prop :=\n  {goal}\n\nprivate theorem check{j} : claim{j} := by\n  unfold claim{j}\n  {steps}"
        )

    def upper(self, objective, rhs, weights, point=None):
        expr = _linear(objective)
        goal = f"∀ {self.z} : ℝ, {self.assumption} → {expr} ≤ {_real(rhs)}"
        steps = f"intro {self.z} h\n    {self.unpack}\n    {_dual(weights)}"
        if point is not None:
            goal = f"({goal}) ∧\n  (∃ {self.z} : ℝ, {self.assumption} ∧ {expr} = {_real(rhs)})"
            values = ", ".join(map(_real, point))
            steps = (
                f"constructor\n  · {steps}\n  · refine ⟨{values}, ?_⟩\n    norm_num [{self.domain}]"
            )
        else:
            steps = steps.replace("\n    ", "\n  ")
        self.claim(goal, steps)

    def unlimited(self, objective, direction):
        point = self.region.point
        offset = dot(objective, point)
        values = ", ".join(
            f"{_real(p)} + (t - {_real(offset)}) * {_real(d)}"
            for p, d in zip(point, direction, strict=True)
        )
        goal = f"∀ t : ℝ, ∃ {self.z} : ℝ, {self.assumption} ∧ {_linear(objective)} = t"
        self.claim(
            goal, f"intro t\n  refine ⟨{values}, ?_⟩\n  unfold {self.domain}\n  ring_nf\n  norm_num"
        )

    def finish(self):
        body = "\n\n".join(self.blocks)
        joined = " ∧ ".join(self.claims)
        results = ", ".join(f"check{i}" for i in range(len(self.claims)))
        if len(self.claims) > 1:
            results = "⟨" + results + "⟩"
        return f"""-- Exact claims about the compiled inequalities over real coefficients.
-- Physical assumptions, the data and construction of the matrix are external.
import PhysicsCAS

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

{body}

theorem constraints : {joined} :=
  {results}

end Generated
#print axioms Generated.constraints
"""


def generate(run):
    """Full coefficient bounds and worst-case widths. All witnesses are explicit."""
    if run.region is None:
        raise ValueError("Нет системы неравенств")
    proof = Proof()
    proof.use(run.region)
    if run.region.contradiction is not None:
        proof.upper((0,) * run.region.size, -1, run.region.contradiction)
    else:
        for j, interval in enumerate(run.full.coefficients):
            objective = unit(run.region.size, j)
            if isinstance(interval, Unbounded):
                proof.unlimited(objective, interval.direction)
            else:
                lo, hi = interval.lo, interval.hi
                proof.upper(scale(objective, -1), -lo.value, lo.weights, lo.point)
                proof.upper(objective, hi.value, hi.weights, hi.point)
        for case in run.widths:
            proof.use(case.region)
            if isinstance(case.maximum, Unbounded):
                proof.unlimited(case.objective, case.maximum.direction)
            else:
                edge = case.maximum
                proof.upper(case.objective, edge.value, edge.weights, edge.point)
    return proof.finish()
