"""Integer rectangle certificates for the worst remaining diameter of a continuous parameter."""

from math import lcm

import sympy as sp

from .design import Span, conditional
from .scan import Cell


def cell(run, row):
    signals = {k: Span(*map(sp.Rational, v)) for k, v in row["predictions"].items()}
    domains = [conditional(signals, run.probes, run.observed, run.biases, v) for v in (False, True)]
    return Cell(Span(*map(sp.Rational, row["interval"])), row["status"], signals, *domains)


def boxes(rows, extra):
    sx = lcm(*(int(z.q) for x, _ in rows for z in (x.lo, x.hi)), int(extra.q))
    sy = lcm(*(int(z.q) for _, y in rows for z in (y.lo, y.hi)))
    entries = [f"⟨{sx * x.lo}, {sx * x.hi}, {sy * y.lo}, {sy * y.hi}⟩" for x, y in rows]
    return sx, sy, entries


def generate(run, theorem):
    info = run.report["recommendation"]
    if not info:
        raise ValueError(
            "Для доказательства scan нужна хотя бы одна будущая проба и известные границы"
        )
    cells = [cell(run, r) for r in run.report["cells"] if r["status"] != "OUT"]
    parts = [
        """-- Upper spread of each outer rectangle union, and lower witnesses from inner boxes.
-- Inclusion of the physical response in these envelopes is computed outside Lean.
import PhysicsCAS.Measure

open PhysicsCAS.Measure
namespace Generated
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
"""
    ]
    claims = []
    proofs = []
    for idx, (key, bound) in enumerate(sorted(info["bounds"].items())):
        p = run.probes[key]
        rows = [(c.domain, c.reading(p, False)) for c in cells]
        u = sp.Rational(bound["upper"])
        sx, sy, entries = boxes(rows, u)
        name = f"envelope{idx}"
        parts.append(f"-- {key}\ndef {name} : List Box := [\n  " + ",\n  ".join(entries) + "]\n")
        claims.append(
            f"(∀ x z y : ℝ, Fits {sx} {sy} {name} x y → Fits {sx} {sy} {name} z y → x - z ≤ ({u} : ℝ))"
        )
        proofs.append(f"""  · intro x z y hx hz
    have h : check {name} {u * sx} = true := by decide +kernel
    have b := diameter (by norm_num) h x z y hx hz
    convert b using 1
    norm_num""")
        if not bound["shared"]:
            continue
        shared = bound["shared"]
        lo, hi = map(sp.Rational, shared["parameters"])
        y = sp.Rational(shared["reading"])

        def pick(t, probe=p, target=y):
            for c in cells:
                if c.status == "IN" and c.domain.lo <= t <= c.domain.hi:
                    v = c.reading(probe, True)
                    if v and v.lo <= target <= v.hi:
                        return c.domain, v
            raise ArithmeticError("Не найдено общее показание")

        sx, sy, entries = boxes([pick(hi), pick(lo)], hi - lo)
        inner = f"witness{idx}"
        parts.append(f"def {inner} : List Box := [" + ", ".join(entries) + "]\n")
        claims.append(
            f"(∃ x z y : ℝ, Fits {sx} {sy} {inner} x y ∧ Fits {sx} {sy} {inner} z y ∧ x - z = ({bound['lower']} : ℝ))"
        )
        proofs.append(f"""  · refine ⟨{hi}, {lo}, {y}, ?_, ?_, ?_⟩
    · refine ⟨{entries[0]}, ?_⟩
      norm_num [witness{idx}]
    · refine ⟨{entries[1]}, ?_⟩
      norm_num [witness{idx}]
    · norm_num""")
    intro = "  refine ⟨" + ", ".join(" ?_" for _ in claims) + "⟩\n" if len(claims) > 1 else ""
    parts.append(
        "theorem measurements :\n    "
        + " ∧\n    ".join(claims)
        + " := by\n"
        + intro
        + "\n".join(proofs)
    )
    parts.append(f"\nend Generated\n#print axioms {theorem}\n")
    return "\n".join(parts)
