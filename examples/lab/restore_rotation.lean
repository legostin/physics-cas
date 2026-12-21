-- Generated for the final ODE in normalized coordinates.
-- This theorem does not certify the metric, parameter fit or independence.
import PhysicsCAS.Lab
open PhysicsCAS PhysicsCAS.Signal PhysicsCAS.Lab
namespace Generated
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
variable {I : Set ℝ}

theorem conservation
    (p_a : ℝ)
    (ho : IsOpen I)
    (hc : IsPreconnected I)
    (q_x q_y q_vx q_vy : Curve I)
    (h_x : ∀ u ∈ I, q_x.rate u = (q_vx.value u))
    (h_y : ∀ u ∈ I, q_y.rate u = (q_vy.value u))
    (h_vx : ∀ u ∈ I, q_vx.rate u = (((-1 : ℝ) * p_a) * (q_x.value u)))
    (h_vy : ∀ u ∈ I, q_vy.rate u = (((-1 : ℝ) * p_a) * (q_y.value u)))
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    (plus (product q_vx q_y) (product (product (constant (-1)) q_vy) q_x)).value s = (plus (product q_vx q_y) (product (product (constant (-1)) q_vy) q_x)).value t ∧
    (plus (raised q_vx 2) (product (constant p_a) (raised q_x 2))).value s = (plus (raised q_vx 2) (product (constant p_a) (raised q_x 2))).value t ∧
    (plus (product q_vx q_vy) (product (product (constant p_a) q_x) q_y)).value s = (plus (product q_vx q_vy) (product (product (constant p_a) q_x) q_y)).value t ∧
    (plus (raised q_vy 2) (product (constant p_a) (raised q_y 2))).value s = (plus (raised q_vy 2) (product (constant p_a) (raised q_y 2))).value t := by
  have c1 : (plus (product q_vx q_y) (product (product (constant (-1)) q_vy) q_x)).value s = (plus (product q_vx q_y) (product (product (constant (-1)) q_vy) q_x)).value t := by
    apply Signal.conserved (plus (product q_vx q_y) (product (product (constant (-1)) q_vy) q_x)) ho hc _ hs ht
    intro u hu
    lab_discharge simp only [plus, product, raised, constant, param, reciprocal, Nat.reduceSub, Nat.cast_ofNat, h_x u hu, h_y u hu, h_vx u hu, h_vy u hu]
  have c2 : (plus (raised q_vx 2) (product (constant p_a) (raised q_x 2))).value s = (plus (raised q_vx 2) (product (constant p_a) (raised q_x 2))).value t := by
    apply Signal.conserved (plus (raised q_vx 2) (product (constant p_a) (raised q_x 2))) ho hc _ hs ht
    intro u hu
    lab_discharge simp only [plus, product, raised, constant, param, reciprocal, Nat.reduceSub, Nat.cast_ofNat, h_x u hu, h_y u hu, h_vx u hu, h_vy u hu]
  have c3 : (plus (product q_vx q_vy) (product (product (constant p_a) q_x) q_y)).value s = (plus (product q_vx q_vy) (product (product (constant p_a) q_x) q_y)).value t := by
    apply Signal.conserved (plus (product q_vx q_vy) (product (product (constant p_a) q_x) q_y)) ho hc _ hs ht
    intro u hu
    lab_discharge simp only [plus, product, raised, constant, param, reciprocal, Nat.reduceSub, Nat.cast_ofNat, h_x u hu, h_y u hu, h_vx u hu, h_vy u hu]
  have c4 : (plus (raised q_vy 2) (product (constant p_a) (raised q_y 2))).value s = (plus (raised q_vy 2) (product (constant p_a) (raised q_y 2))).value t := by
    apply Signal.conserved (plus (raised q_vy 2) (product (constant p_a) (raised q_y 2))) ho hc _ hs ht
    intro u hu
    lab_discharge simp only [plus, product, raised, constant, param, reciprocal, Nat.reduceSub, Nat.cast_ofNat, h_x u hu, h_y u hu, h_vx u hu, h_vy u hu]
  exact ⟨c1, c2, c3, c4⟩

end Generated

#print axioms Generated.conservation
