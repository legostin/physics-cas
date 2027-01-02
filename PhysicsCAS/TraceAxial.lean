module

public import PhysicsCAS.AxialConservation
import PhysicsCAS.TraceWave
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1400000

public section
namespace Cross.Axial

/-! Apply the generated theorem to the four equations before
factorization. No branch formula or moving-phase hypothesis enters. -/

variable {K : Type*} [Field K] [CharZero K]
variable {D L : Op K} {w k r a b c d u z v y : K}

theorem automatic (g : Flow D L w k) (e : Equations w k a b c d)
    (h : D (b+c)=L (a+d)) : False := by
  refine Generated.constraints D L k (b^2/w) (b*c/w) (c^2/w) d a w
    (b+c) (a+d) ((b+c)^2/w) (by ring) ?_ ?_ g.lk ?_ g.nw ?_ h g.nk ?_ ?_ ?_ ?_ ?_ ?_
  · field_simp [g.nw]
    ring
  · rw [g.dk]; ring
  · rw [g.dw,one_mul]
  · field_simp [g.nw]
  · field_simp [g.nw]
    linear_combination e.first
  · field_simp [g.nw]
    linear_combination b*e.mixed
  · field_simp [g.nw]
    linear_combination c*e.mixed
  · field_simp [g.nw]
    linear_combination e.last
  · field_simp [g.nw]
    linear_combination e.compatible
  · field_simp [g.nw]
    ring

theorem automatic_pair (g : Medium D L w k r) (m : Signal D L w u z) (n : Signal D L w v y)
    (det : u*y-z*v≠0) (nz : z≠0) (ny : y≠0)
    (A : Null D L w (inner r u z u z)) (B : Null D L w (inner r v y v y))
    (o : inner r u z v y=0) : False := by
  obtain ⟨a,b,c,d,i,j⟩ := rate_choose D det
  exact automatic g.toFlow (equations g m n det i j A B o
    (compatible g m n i j nz ny o)) (trace_rate g m n det i j)

end Cross.Axial
