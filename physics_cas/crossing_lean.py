"""Specialize the sharp screening rule to parsed rational channel bands."""

from . import crossing

LEMMAS = ("Cross.classification", "Cross.dictionary", "Cross.test", "Cross.blind", "Cross.sampling")


def certificate(row):
    crossing.audit(row)
    if row["input"].get("mode") == "schedule":
        return schedule(row)
    bands = ",\n   ".join(
        f"⟨.{k}, {str(t == 'im').lower()}, ({p}), ({a}), ({b})⟩"
        for k, t, p, a, b, _ in row["bands"]
    )
    radii = " ".join(f"({row['proof'][key]['radius']})" for key in crossing.CUTS)
    checks = "\n".join(f"#print axioms {t}" for t in LEMMAS)
    return f"""import PhysicsCAS.CrossLab

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Generated
open Cross

def readings : List Band :=
  [{bands}]

theorem constraints : Report readings {radii} := by
  apply Cross.summary <;> decide +kernel

end Generated

#print axioms Generated.constraints
{checks}
"""


def schedule(row):
    def axis(name):
        probes = row["axes"][name]["sites"]
        points = ", ".join(f"({x})" for x, _ in probes)
        order = "".join(f"if t=({x}) then {n} else " for x, n in probes if n)
        return f"def {name}Set : Finset ℚ := {{{points}}}\ndef {name}Order ({'t' if order else '_'} : ℚ) : ℕ := {order}0"

    d, e = row["input"]["degrees"]
    neg = "¬ " if row["status"] == "insufficient" else ""
    checks = "\n".join(f"#print axioms {t}" for t in LEMMAS)
    return f"""import PhysicsCAS.CrossLab

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Generated
open Cross

{axis("u")}
{axis("v")}

theorem constraints {{E : Type}} [Field E] [CharZero E]
    (F : Frame E) (i : E) (f : Fixed F i) (j : i^2= -1)
    (r : HasRoots E) (u v : E) (x : RightMoving F u) (y : LeftMoving F v)
    (p : F.u u ≠ 0) (q : F.v v ≠ 0)
    (ι : ℚ →+* E) (l : ∀ z, Fixed F (ι z)) :
    {neg}Decides F ι u v uSet vSet uOrder vOrder {d} {e} := by
  rw [sampling F i f j r u v x y p q ι l uSet vSet uOrder vOrder {d} {e}
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)]
  decide +kernel

end Generated

#print axioms Generated.constraints
{checks}
"""
