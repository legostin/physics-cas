"""Proofs on the outward-rounded coefficient system after compilation."""

from fractions import Fraction as F

from .contrast import dot
from .portal_search import fixed_constraints, master, roots
from .synthesis_lean import Proof, _real


class PortalProof(Proof):
    def finish(self):
        return (
            super()
            .finish()
            .replace("import PhysicsCAS\n", "import PhysicsCAS.Portals\n")
            .replace("maxHeartbeats 2500000", "maxHeartbeats 16000000")
        )


def _linear(row):
    return " + ".join(f"{_real(x)} * z{i}" for i, x in enumerate(row) if x) or "(0 : ℝ)"


def _excluded(proof, problem, vertices, record):
    names, cols, rhs = master(problem, vertices, False)
    prices = [F(record["dual"].get(str(i), 0)) for i in range(len(rhs))]
    value = dot(prices, rhs)
    if value >= 0 or min(prices) < 0:
        raise ArithmeticError("Неверная двойственная оценка")
    kept = [i for i, k in enumerate(names) if not k.endswith("-")]
    cols = [cols[i] for i in kept]
    positive = [i for i, k in enumerate(kept) if not names[k].endswith("+")]
    params = " ".join(f"z{j}" for j in range(len(kept)))
    assumptions = [f"0 ≤ z{j}" for j in positive]
    ids = [f"hz{j}" for j in positive]
    terms = []
    for j, col in enumerate(cols):
        residual = dot(prices, col)
        if residual < 0 or (residual and j not in positive):
            raise ArithmeticError("Ошибка в коэффициентах двойственной оценки")
        if residual:
            terms.append(f"{_real(residual)} * hz{j}")
    for i, (weight, b) in enumerate(zip(prices, rhs, strict=True)):
        if weight:
            assumptions.append(f"{_linear([col[i] for col in cols])} ≤ {_real(b)}")
            ids.append(f"h{i}")
            terms.append(f"{_real(weight)} * h{i}")
    goal = " →\n  ".join([*assumptions, "False"])
    proof.claim(
        f"∀ {params} : ℝ,\n  {goal}",
        f"""intro {params} {" ".join(ids)}
  have no : 0 ≤ {_real(value)} := by
    linear_combination {" + ".join(terms)}
  norm_num at no""",
    )


def _candidate(proof, problem, record):
    values = record["fit"]
    limits = fixed_constraints(problem, record["coefficients"])
    names = list(problem.nuisance)
    chosen = ", ".join(_real(F(values.get(k, 0))) for k in names)
    conditions = [
        ("0 < " if name == "inverse" or name.startswith("gain") else "0 ≤ ") + f"z{i}"
        for i, name in enumerate(names)
    ]
    for row, b in zip(zip(*problem.nuisance.values(), strict=True), limits, strict=True):
        conditions.append(f"{_linear(row)} ≤ {_real(b)}")
    params = " ".join(f"z{i}" for i in range(len(names)))
    goal = " ∧\n  ".join(conditions)
    proof.claim(f"∃ {params} : ℝ,\n  {goal}", f"refine ⟨{chosen}, ?_⟩\n  norm_num")


def proof(report, tasks):
    result = PortalProof()
    for signs, problem in tasks.items():
        branch = report["portals"]["branches"][signs]
        if branch["status"] == "EXCLUDED" and not branch["splits"]:
            claims = []
            for i, vertices in enumerate(roots(problem.dimension)):
                _excluded(result, problem, vertices, branch["leaves"][str(i)])
                claims.append(result.claims[-1])
            branch["lean"] = {"excluded_roots": claims}
        if (record := branch.get("integer", {})).get("status") == "MINIMUM":
            _candidate(result, problem, record)
            branch["lean"] = {
                "fixed_coefficients": record["coefficients"],
                "fit": result.claims[-1],
            }
    return result
