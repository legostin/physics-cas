-- Exact claims about the compiled inequalities over real coefficients.
-- Physical assumptions, the data and construction of the matrix are external.
import PhysicsCAS.Mixtures
open Layered

namespace Generated
set_option maxHeartbeats 14000000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ (s : Finset ℕ) (m w : ℕ → ℝ) (v o : ℝ), 0 ≤ v →
  Layered.readAt s m w v o (1/150 : ℝ) 0 ≤ (156/5 : ℝ) → (-89/250 : ℝ) ≤ Layered.readAt s m w v o (1/150 : ℝ) (584 : ℝ) →
  (40 : ℝ) ≤ (∑ i ∈ s, w i * Layered.dropAt (584 : ℝ) (m i)) →
  (215491/25000 : ℝ) < v

private theorem check0 : claim0 := by
  unfold claim0
  intro s m w v o hv hx hz level
  have b0 : Box (Real.exp (-73/150 : ℝ)) (61467188942979/100000000000000 : ℝ) (3073359447149/5000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-73/150 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b1 := Box.double (l:=(18891076582759/50000000000000 : ℝ)) (u:=(37782153165521/100000000000000 : ℝ)) (y:=(-73/75 : ℝ)) b0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b2 := Box.double (l:=(7137455489113/50000000000000 : ℝ)) (u:=(14274910978229/100000000000000 : ℝ)) (y:=(-146/75 : ℝ)) b1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b3 := Box.double (l:=(1018865417181/50000000000000 : ℝ)) (u:=(509432708591/25000000000000 : ℝ)) (y:=(-292/75 : ℝ)) b2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b4 : Box (Real.exp (-(584 : ℝ) * (1/150 : ℝ))) (1018865417181/50000000000000 : ℝ) (509432708591/25000000000000 : ℝ) := by
    rw [show -(584 : ℝ) * (1/150 : ℝ) = (-292/75 : ℝ) by norm_num]
    exact b3
  have b5 := Box.sub (l:=(24490567291409/25000000000000 : ℝ)) (u:=(48981134582819/50000000000000 : ℝ)) (Box.exactVal (1 : ℝ)) b4 (by norm_num) (by norm_num)
  exact Mixtures.extremes (r:=(215491/25000 : ℝ)) (t:=(40 : ℝ)) s m w v o (1/150 : ℝ) (584 : ℝ) hx hz b5 hv (by norm_num) (by norm_num) level

theorem constraints : claim0 :=
  check0

end Generated
#print axioms Generated.constraints
