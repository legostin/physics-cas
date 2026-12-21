-- Generated for the final ODE in normalized coordinates.
-- This theorem does not certify the metric, parameter fit or independence.
import PhysicsCAS.Lab
open PhysicsCAS PhysicsCAS.Signal PhysicsCAS.Lab
namespace Generated
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
variable {I : Set ℝ}

theorem conservation
    (p_a p_b p_c : ℝ)
    (ho : IsOpen I)
    (hc : IsPreconnected I)
    (q_x q_y q_z : Curve I)
    (h_x : ∀ u ∈ I, q_x.rate u = ((p_a * (q_y.value u)) * (q_z.value u)))
    (h_y : ∀ u ∈ I, q_y.rate u = ((p_b * (q_x.value u)) * (q_z.value u)))
    (h_z : ∀ u ∈ I, q_z.rate u = ((p_c * (q_x.value u)) * (q_y.value u)))
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    (plus (product (constant p_a) (raised q_y 2)) (product (product (constant (-1)) (constant p_b)) (raised q_x 2))).value s = (plus (product (constant p_a) (raised q_y 2)) (product (product (constant (-1)) (constant p_b)) (raised q_x 2))).value t ∧
    (plus (product (constant p_a) (raised q_z 2)) (product (product (constant (-1)) (constant p_c)) (raised q_x 2))).value s = (plus (product (constant p_a) (raised q_z 2)) (product (product (constant (-1)) (constant p_c)) (raised q_x 2))).value t := by
  have c1 : (plus (product (constant p_a) (raised q_y 2)) (product (product (constant (-1)) (constant p_b)) (raised q_x 2))).value s = (plus (product (constant p_a) (raised q_y 2)) (product (product (constant (-1)) (constant p_b)) (raised q_x 2))).value t := by
    apply Signal.conserved (plus (product (constant p_a) (raised q_y 2)) (product (product (constant (-1)) (constant p_b)) (raised q_x 2))) ho hc _ hs ht
    intro u hu
    lab_discharge simp only [plus, product, raised, constant, param, reciprocal, Nat.reduceSub, Nat.cast_ofNat, h_x u hu, h_y u hu, h_z u hu]
  have c2 : (plus (product (constant p_a) (raised q_z 2)) (product (product (constant (-1)) (constant p_c)) (raised q_x 2))).value s = (plus (product (constant p_a) (raised q_z 2)) (product (product (constant (-1)) (constant p_c)) (raised q_x 2))).value t := by
    apply Signal.conserved (plus (product (constant p_a) (raised q_z 2)) (product (product (constant (-1)) (constant p_c)) (raised q_x 2))) ho hc _ hs ht
    intro u hu
    lab_discharge simp only [plus, product, raised, constant, param, reciprocal, Nat.reduceSub, Nat.cast_ofNat, h_x u hu, h_y u hu, h_z u hu]
  exact ⟨c1, c2⟩

end Generated

#print axioms Generated.conservation
