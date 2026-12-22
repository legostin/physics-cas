-- Generated for the final ODE in normalized coordinates.
-- This theorem does not certify the metric, parameter fit or independence.
import PhysicsCAS.Lab
open PhysicsCAS PhysicsCAS.Signal PhysicsCAS.Lab
namespace Generated
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
variable {I : Set ℝ}

theorem conservation
    (ho : IsOpen I)
    (hc : IsPreconnected I)
    (q_gbar q_gobs : Curve I)
    (hne0 : ∀ u ∈ I, (q_gbar.value u) ≠ 0)
    (hne1 : ∀ u ∈ I, (q_gobs.value u) ≠ 0)
    (h_gbar : ∀ u ∈ I, q_gbar.rate u = ((q_gbar.value u) * (((-3 : ℝ) * ((q_gbar.value u) ^ 2)) + ((5 : ℝ) * ((q_gobs.value u) ^ 2)))))
    (h_gobs : ∀ u ∈ I, q_gobs.rate u = ((q_gobs.value u) * (((-1 : ℝ) * ((q_gbar.value u) ^ 2)) + ((3 : ℝ) * ((q_gobs.value u) ^ 2)))))
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    (plus (product (reciprocal q_gbar hne0) (raised q_gobs 3)) (product (product (constant (-1)) (raised (reciprocal q_gbar hne0) 3)) (raised q_gobs 5))).value s = (plus (product (reciprocal q_gbar hne0) (raised q_gobs 3)) (product (product (constant (-1)) (raised (reciprocal q_gbar hne0) 3)) (raised q_gobs 5))).value t := by
  have c1 : (plus (product (reciprocal q_gbar hne0) (raised q_gobs 3)) (product (product (constant (-1)) (raised (reciprocal q_gbar hne0) 3)) (raised q_gobs 5))).value s = (plus (product (reciprocal q_gbar hne0) (raised q_gobs 3)) (product (product (constant (-1)) (raised (reciprocal q_gbar hne0) 3)) (raised q_gobs 5))).value t := by
    apply Signal.conserved (plus (product (reciprocal q_gbar hne0) (raised q_gobs 3)) (product (product (constant (-1)) (raised (reciprocal q_gbar hne0) 3)) (raised q_gobs 5))) ho hc _ hs ht
    intro u hu
    have nz0 := hne0 u hu
    have nz1 := hne1 u hu
    lab_discharge simp only [plus, product, raised, constant, param, reciprocal, Nat.reduceSub, Nat.cast_ofNat, h_gbar u hu, h_gobs u hu]
  exact c1

end Generated

#print axioms Generated.conservation
