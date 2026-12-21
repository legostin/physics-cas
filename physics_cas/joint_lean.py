"""Lean certificates for projected outer envelopes and explicit inner witnesses."""

import sympy as sp

from .design import Span
from .measure_lean import real
from .scan_lean import boxes


def span(pair):
    return Span(*map(sp.Rational, pair))


def witness(run, point, more=None):
    """Recheck a concrete parameter tuple against every affine band in its cell."""
    cell = run.report["cells"][point["cell"]]
    vals = list(map(sp.Rational, point["values"]))
    claims = []
    for v, (a, b) in zip(vals, cell["box"], strict=True):
        claims.extend([f"{real(a)} ≤ {real(v)}", f"{real(v)} ≤ {real(b)}"])
    for name, y in (run.observed | (more or {})).items():
        c, row, error = cell["signals"][name]
        terms = [real(c)] + [
            f"{real(q)} * {real(v)}" for q, v in zip(row, vals, strict=True) if q != "0"
        ]
        f = " + ".join(terms)
        e = run.probes[name].error
        claims.extend(
            [
                f"{f} + {real(error)} ≤ {real(y)} + {real(e)}",
                f"{real(y)} - {real(e)} ≤ {f} - {real(error)}",
            ]
        )
    return claims


def generate(run, theorem):
    report = run.report
    decl = [
        """-- Conditional on externally computed boxes and affine error bounds.
-- Inner witnesses include all past observations and the same offset per instrument.
import PhysicsCAS.Measure

open PhysicsCAS.Measure
namespace Generated
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
"""
    ]
    names = []

    def claim(goal, proof):
        name = f"claim{len(names)}"
        names.append(name)
        decl.append(
            f"def {name} : Prop :=\n  {goal}\nprivate theorem prove{len(names) - 1} : {name} := by\n  unfold {name}\n  {proof}\n"
        )

    coords = report["coordinates"]
    j = coords.index(report["target"])
    plan = report["recommendation"]
    if plan:
        for idx, (key, info) in enumerate(sorted(plan["bounds"].items())):
            decl.append("-- " + key)
            k = real(info["slope"])
            rows = [(span(a), span(b)) for a, b in info["boxes"]]
            upper = sp.Rational(info["upper"])
            sx, sy, entries = boxes(rows, upper)
            env = f"envelope{idx}"
            decl.append(f"def {env} : List Box := [\n  " + ",\n  ".join(entries) + "]\n")
            claim(
                f"∀ x z y : ℝ, Fits {sx} {sy} {env} (x - {k}*y) y →\n    Fits {sx} {sy} {env} (z - {k}*y) y → x - z ≤ {real(upper)}",
                f"""intro x z y hx hz
  have h : check {env} {sx * upper} = true := by decide +kernel
  have bound := diameter (by norm_num) h _ _ _ hx hz
  rw [sub_sub_sub_cancel_right] at bound
  exact bound.trans (by norm_num)""",
            )
            if pair := info["shared"]:
                claims = []
                for point in pair["points"]:
                    claims.extend(witness(run, point, {key: pair["reading"]}))
                a, b = [real(p["values"][j]) for p in pair["points"]]
                claims.append(f"{b} - {a} = {real(info['lower'])}")
                claim(" ∧\n    ".join(claims), "norm_num")
    optional = report["input"]["joint"].get("optional", [])
    checked = set()
    for model in report["models"]:
        excluded = sorted(coords.index(v) for v in optional if v not in model["allowed"])
        if p := model["witness"]:
            claims = witness(run, p)
            claims.extend(f"{real(p['values'][i])} = 0" for i in excluded)
            if claims:
                decl.append("-- Compatible support " + (", ".join(model["allowed"]) or "∅"))
                claim(" ∧\n    ".join(claims), "norm_num")
        elif model["status"] == "REJECTED" and report["cells"]:
            # If the retained physical boxes already exclude this support, no
            # polytope elimination or numerical sign check has to be trusted here.
            for i in excluded:
                ranges = [span(cell["box"][i]) for cell in report["cells"]]
                if i in checked:
                    break
                if all(v.lo > 0 or v.hi < 0 for v in ranges):
                    checked.add(i)
                    decl.append("-- Excluded zero coordinate " + coords[i])
                    claim(
                        " ∧\n    ".join(
                            f"¬ ({real(v.lo)} ≤ 0 ∧ (0 : ℝ) ≤ {real(v.hi)})" for v in ranges
                        ),
                        "norm_num",
                    )
                    break
    if not names:
        raise ValueError("Нет проверяемого плана или свидетеля совместимости joint")
    proofs = [f"prove{i}" for i in range(len(names))]
    rhs = proofs[0] if len(names) == 1 else "⟨" + ", ".join(proofs) + "⟩"
    decl.append("theorem measurements : " + " ∧ ".join(names) + " :=\n  " + rhs)
    decl.append(f"\nend Generated\n#print axioms {theorem}\n")
    return "\n".join(decl)
