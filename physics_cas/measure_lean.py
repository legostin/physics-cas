"""Generate Lean proofs about readout bands, conditional on the external ODE enclosures."""

import sympy as sp

from .design import conditional

THEOREM = "Generated.measurements"


def real(q):
    return f"({q} : ℝ)"


def exclude(run, names, group, future):
    """No choices of offsets and common future readings satisfy the outer bands."""
    symbols = ["a", "b"][: len(names)]
    variables = symbols + [f"y{i}" for i in range(len(future))]
    known = {k: real(y) for k, y in run.observed.items() if run.probes[k].group == group}
    readings = known | {k: f"y{i}" for i, k in enumerate(future)}
    rows = []
    prior = run.biases[group]
    for name, offset in zip(names, symbols, strict=True):
        rows.extend((f"{real(prior.lo)} ≤ {offset}", f"{offset} ≤ {real(prior.hi)}"))
        for key, value in readings.items():
            span = run.predictions[name][key].pad(run.probes[key].error)
            rows.extend(
                (f"{real(span.lo)} + {offset} ≤ {value}", f"{value} ≤ {real(span.hi)} + {offset}")
            )
    goal = "∀ (" + " ".join(variables) + " : ℝ),\n    " + " →\n    ".join([*rows, "False"])
    return goal, "  intros\n  linarith"


def witness(run, name, offsets, future):
    """The same bias works for every value in each supplied prediction interval."""
    goals = []
    for group, b in offsets.items():
        cap = run.biases[group]
        goals.extend((f"{real(cap.lo)} ≤ {real(b)}", f"{real(b)} ≤ {real(cap.hi)}"))
    for key, y in (run.observed | future).items():
        p = run.probes[key]
        b = offsets[p.group]
        v = run.predictions[name][key]
        goals.extend(
            (
                f"{real(v.hi)} + {real(b)} - {real(p.error)} ≤ {real(y)}",
                f"{real(y)} ≤ {real(v.lo)} + {real(b)} + {real(p.error)}",
            )
        )
    return " ∧\n    ".join(goals), "  norm_num"


def generate(run):
    r = run.report
    if "two_step" in r:
        from . import precision_lean

        return precision_lean.generate(run)
    if "families" in r:
        from . import families_lean

        return families_lean.generate(run, THEOREM)
    if "coordinates" in r:
        from . import joint_lean

        return joint_lean.generate(run, THEOREM)
    if "parameter" in r:
        from . import scan_lean

        return scan_lean.generate(run, THEOREM)
    if "failure" in r:
        raise ValueError("Нет подтверждённых границ для Lean")
    claims = []
    for name in sorted(run.predictions):
        if name not in r["survivors"]:
            group = next(
                k for k, v in r["offsets"][name].items() if sp.Rational(v[0]) > sp.Rational(v[1])
            )
            claims.append(exclude(run, [name], group, []))
        elif name in r["confirmed_compatible"] and run.observed:
            ranges = conditional(run.predictions[name], run.probes, run.observed, run.biases, True)
            claims.append(witness(run, name, {k: v.mid() for k, v in ranges.items()}, {}))
    for pair in r["pairs"]:
        if "separation" in pair:
            w = pair["separation"]
            claims.append(exclude(run, pair["models"], w["group"], w["probes"]))
        elif pair["common_outcome"]:
            obs = pair["common_outcome"]
            for name, b in zip(pair["models"], obs["offsets"], strict=True):
                claims.append(
                    witness(
                        run,
                        name,
                        {k: sp.Rational(v) for k, v in b.items()},
                        {k: sp.Rational(v) for k, v in obs["readings"].items()},
                    )
                )
    if not claims:
        raise ValueError("Нет заключения для проверки Lean")
    blocks = []
    names = []
    for i, (goal, proof) in enumerate(claims):
        names.append(f"check{i}")
        blocks.append(f"private theorem check{i} : {goal} := by\n{proof}")
    conclusion = " ∧\n    ".join(f"({goal})" for goal, _ in claims)
    evidence = names[0] if len(names) == 1 else "⟨" + ", ".join(names) + "⟩"
    return f"""-- Conditional statements about the supplied enclosures and bounded errors.
-- Integration, physical reduction and optimization are external to these proofs.
import PhysicsCAS

namespace Generated
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

{(chr(10) * 2).join(blocks)}

theorem measurements :
    {conclusion} :=
  {evidence}

end Generated
#print axioms {THEOREM}
"""
