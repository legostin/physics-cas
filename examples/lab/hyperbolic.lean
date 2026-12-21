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
    (q_x q_y q_vx q_vy : Curve I)
    (hne0 : ∀ u ∈ I, (q_y.value u) ≠ 0)
    (h_x : ∀ u ∈ I, q_x.rate u = (q_vx.value u))
    (h_y : ∀ u ∈ I, q_y.rate u = (q_vy.value u))
    (h_vx : ∀ u ∈ I, q_vx.rate u = ((((2 : ℝ) * (q_vx.value u)) * (q_vy.value u)) * ((q_y.value u)⁻¹)))
    (h_vy : ∀ u ∈ I, q_vy.rate u = (((q_y.value u)⁻¹) * (((q_vy.value u) ^ 2) + ((-1 : ℝ) * ((q_vx.value u) ^ 2)))))
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    (product q_vx (raised (reciprocal q_y hne0) 2)).value s = (product q_vx (raised (reciprocal q_y hne0) 2)).value t ∧
    (product (raised (reciprocal q_y hne0) 2) (plus (product q_vx q_x) (product q_vy q_y))).value s = (product (raised (reciprocal q_y hne0) 2) (plus (product q_vx q_x) (product q_vy q_y))).value t ∧
    (product (raised (reciprocal q_y hne0) 2) (plus (product q_vx (plus (raised q_x 2) (product (constant (-1)) (raised q_y 2)))) (product (product (product (constant (2)) q_vy) q_x) q_y))).value s = (product (raised (reciprocal q_y hne0) 2) (plus (product q_vx (plus (raised q_x 2) (product (constant (-1)) (raised q_y 2)))) (product (product (product (constant (2)) q_vy) q_x) q_y))).value t ∧
    (product (raised (reciprocal q_y hne0) 2) (plus (raised q_vx 2) (raised q_vy 2))).value s = (product (raised (reciprocal q_y hne0) 2) (plus (raised q_vx 2) (raised q_vy 2))).value t := by
  have c1 : (product q_vx (raised (reciprocal q_y hne0) 2)).value s = (product q_vx (raised (reciprocal q_y hne0) 2)).value t := by
    apply Signal.conserved (product q_vx (raised (reciprocal q_y hne0) 2)) ho hc _ hs ht
    intro u hu
    have nz0 := hne0 u hu
    lab_discharge simp only [plus, product, raised, constant, param, reciprocal, Nat.reduceSub, Nat.cast_ofNat, h_x u hu, h_y u hu, h_vx u hu, h_vy u hu]
  have c2 : (product (raised (reciprocal q_y hne0) 2) (plus (product q_vx q_x) (product q_vy q_y))).value s = (product (raised (reciprocal q_y hne0) 2) (plus (product q_vx q_x) (product q_vy q_y))).value t := by
    apply Signal.conserved (product (raised (reciprocal q_y hne0) 2) (plus (product q_vx q_x) (product q_vy q_y))) ho hc _ hs ht
    intro u hu
    have nz0 := hne0 u hu
    lab_discharge simp only [plus, product, raised, constant, param, reciprocal, Nat.reduceSub, Nat.cast_ofNat, h_x u hu, h_y u hu, h_vx u hu, h_vy u hu]
  have c3 : (product (raised (reciprocal q_y hne0) 2) (plus (product q_vx (plus (raised q_x 2) (product (constant (-1)) (raised q_y 2)))) (product (product (product (constant (2)) q_vy) q_x) q_y))).value s = (product (raised (reciprocal q_y hne0) 2) (plus (product q_vx (plus (raised q_x 2) (product (constant (-1)) (raised q_y 2)))) (product (product (product (constant (2)) q_vy) q_x) q_y))).value t := by
    apply Signal.conserved (product (raised (reciprocal q_y hne0) 2) (plus (product q_vx (plus (raised q_x 2) (product (constant (-1)) (raised q_y 2)))) (product (product (product (constant (2)) q_vy) q_x) q_y))) ho hc _ hs ht
    intro u hu
    have nz0 := hne0 u hu
    lab_discharge simp only [plus, product, raised, constant, param, reciprocal, Nat.reduceSub, Nat.cast_ofNat, h_x u hu, h_y u hu, h_vx u hu, h_vy u hu]
  have c4 : (product (raised (reciprocal q_y hne0) 2) (plus (raised q_vx 2) (raised q_vy 2))).value s = (product (raised (reciprocal q_y hne0) 2) (plus (raised q_vx 2) (raised q_vy 2))).value t := by
    apply Signal.conserved (product (raised (reciprocal q_y hne0) 2) (plus (raised q_vx 2) (raised q_vy 2))) ho hc _ hs ht
    intro u hu
    have nz0 := hne0 u hu
    lab_discharge simp only [plus, product, raised, constant, param, reciprocal, Nat.reduceSub, Nat.cast_ofNat, h_x u hu, h_y u hu, h_vx u hu, h_vy u hu]
  exact ⟨c1, c2, c3, c4⟩

end Generated

#print axioms Generated.conservation
