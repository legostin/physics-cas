-- Generated for the final ODE in normalized coordinates.
-- This theorem does not certify the metric, parameter fit or independence.
import PhysicsCAS.Lab
open PhysicsCAS PhysicsCAS.Signal PhysicsCAS.Lab
namespace Generated
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
variable {I : Set ℝ}

-- Arbitrary differentiable curves. No equations of motion are assumed here.
-- First dL, then dp/dt = L_q + (dp/d(q,v)) · ((q',v') - (v,f)).
theorem variation
    (p_B : ℝ)
    (q_x q_y q_vx q_vy : Curve I)
    {u : ℝ} :
    (product (constant (1/2)) (plus (plus (raised q_vx 2) (raised q_vy 2)) (product (constant p_B) (plus (product q_vy q_x) (product (product (constant (-1)) q_vx) q_y))))).rate u = ((((((q_vx.value u) + (((-1/2 : ℝ) * p_B) * (q_y.value u))) * (q_vx.rate u)) + (((q_vy.value u) + (((1/2 : ℝ) * p_B) * (q_x.value u))) * (q_vy.rate u))) + ((((1/2 : ℝ) * p_B) * (q_vy.value u)) * (q_x.rate u))) + ((((-1/2 : ℝ) * p_B) * (q_vx.value u)) * (q_y.rate u))) ∧
    (plus q_vx (product (product (constant (-1/2)) (constant p_B)) q_y)).rate u = (((1/2 : ℝ) * p_B) * (q_vy.value u)) + ((-1/2 : ℝ) * p_B) * ((q_y.rate u) - (q_vy.value u)) + (1 : ℝ) * ((q_vx.rate u) - (p_B * (q_vy.value u))) ∧
    (plus q_vy (product (product (constant (1/2)) (constant p_B)) q_x)).rate u = (((-1/2 : ℝ) * p_B) * (q_vx.value u)) + ((1/2 : ℝ) * p_B) * ((q_x.rate u) - (q_vx.value u)) + (1 : ℝ) * ((q_vy.rate u) - (((-1 : ℝ) * p_B) * (q_vx.value u))) := by
  have v0 : (product (constant (1/2)) (plus (plus (raised q_vx 2) (raised q_vy 2)) (product (constant p_B) (plus (product q_vy q_x) (product (product (constant (-1)) q_vx) q_y))))).rate u = ((((((q_vx.value u) + (((-1/2 : ℝ) * p_B) * (q_y.value u))) * (q_vx.rate u)) + (((q_vy.value u) + (((1/2 : ℝ) * p_B) * (q_x.value u))) * (q_vy.rate u))) + ((((1/2 : ℝ) * p_B) * (q_vy.value u)) * (q_x.rate u))) + ((((-1/2 : ℝ) * p_B) * (q_vx.value u)) * (q_y.rate u))) := by
    lab_discharge (try simp only [plus, product, raised, constant, param, reciprocal, Nat.reduceSub, Nat.cast_ofNat])
  have v1 : (plus q_vx (product (product (constant (-1/2)) (constant p_B)) q_y)).rate u = (((1/2 : ℝ) * p_B) * (q_vy.value u)) + ((-1/2 : ℝ) * p_B) * ((q_y.rate u) - (q_vy.value u)) + (1 : ℝ) * ((q_vx.rate u) - (p_B * (q_vy.value u))) := by
    lab_discharge (try simp only [plus, product, raised, constant, param, reciprocal, Nat.reduceSub, Nat.cast_ofNat])
  have v2 : (plus q_vy (product (product (constant (1/2)) (constant p_B)) q_x)).rate u = (((-1/2 : ℝ) * p_B) * (q_vx.value u)) + ((1/2 : ℝ) * p_B) * ((q_x.rate u) - (q_vx.value u)) + (1 : ℝ) * ((q_vy.rate u) - (((-1 : ℝ) * p_B) * (q_vx.value u))) := by
    lab_discharge (try simp only [plus, product, raised, constant, param, reciprocal, Nat.reduceSub, Nat.cast_ofNat])
  exact ⟨v0, v1, v2⟩

theorem conservation
    (p_B : ℝ)
    (ho : IsOpen I)
    (hc : IsPreconnected I)
    (q_x q_y q_vx q_vy : Curve I)
    (h_x : ∀ u ∈ I, q_x.rate u = (q_vx.value u))
    (h_y : ∀ u ∈ I, q_y.rate u = (q_vy.value u))
    (h_vx : ∀ u ∈ I, q_vx.rate u = (p_B * (q_vy.value u)))
    (h_vy : ∀ u ∈ I, q_vy.rate u = (((-1 : ℝ) * p_B) * (q_vx.value u)))
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    (product (constant (1/2)) (plus (raised q_vx 2) (raised q_vy 2))).value s = (product (constant (1/2)) (plus (raised q_vx 2) (raised q_vy 2))).value t ∧
    (plus (plus (plus (product q_vy q_x) (product (product (constant (1/2)) (constant p_B)) (raised q_x 2))) (product (product (constant (1/2)) (constant p_B)) (raised q_y 2))) (product (product (constant (-1)) q_vx) q_y)).value s = (plus (plus (plus (product q_vy q_x) (product (product (constant (1/2)) (constant p_B)) (raised q_x 2))) (product (product (constant (1/2)) (constant p_B)) (raised q_y 2))) (product (product (constant (-1)) q_vx) q_y)).value t ∧
    (product (constant (-2)) (plus q_vy (product (constant p_B) q_x))).value s = (product (constant (-2)) (plus q_vy (product (constant p_B) q_x))).value t ∧
    (plus (product (constant (2)) q_vx) (product (product (constant (-2)) (constant p_B)) q_y)).value s = (plus (product (constant (2)) q_vx) (product (product (constant (-2)) (constant p_B)) q_y)).value t := by
  have c1 : (product (constant (1/2)) (plus (raised q_vx 2) (raised q_vy 2))).value s = (product (constant (1/2)) (plus (raised q_vx 2) (raised q_vy 2))).value t := by
    apply Signal.conserved (product (constant (1/2)) (plus (raised q_vx 2) (raised q_vy 2))) ho hc _ hs ht
    intro u hu
    lab_discharge simp only [plus, product, raised, constant, param, reciprocal, Nat.reduceSub, Nat.cast_ofNat, h_x u hu, h_y u hu, h_vx u hu, h_vy u hu]
  have c2 : (plus (plus (plus (product q_vy q_x) (product (product (constant (1/2)) (constant p_B)) (raised q_x 2))) (product (product (constant (1/2)) (constant p_B)) (raised q_y 2))) (product (product (constant (-1)) q_vx) q_y)).value s = (plus (plus (plus (product q_vy q_x) (product (product (constant (1/2)) (constant p_B)) (raised q_x 2))) (product (product (constant (1/2)) (constant p_B)) (raised q_y 2))) (product (product (constant (-1)) q_vx) q_y)).value t := by
    apply Signal.conserved (plus (plus (plus (product q_vy q_x) (product (product (constant (1/2)) (constant p_B)) (raised q_x 2))) (product (product (constant (1/2)) (constant p_B)) (raised q_y 2))) (product (product (constant (-1)) q_vx) q_y)) ho hc _ hs ht
    intro u hu
    lab_discharge simp only [plus, product, raised, constant, param, reciprocal, Nat.reduceSub, Nat.cast_ofNat, h_x u hu, h_y u hu, h_vx u hu, h_vy u hu]
  have c3 : (product (constant (-2)) (plus q_vy (product (constant p_B) q_x))).value s = (product (constant (-2)) (plus q_vy (product (constant p_B) q_x))).value t := by
    apply Signal.conserved (product (constant (-2)) (plus q_vy (product (constant p_B) q_x))) ho hc _ hs ht
    intro u hu
    lab_discharge simp only [plus, product, raised, constant, param, reciprocal, Nat.reduceSub, Nat.cast_ofNat, h_x u hu, h_y u hu, h_vx u hu, h_vy u hu]
  have c4 : (plus (product (constant (2)) q_vx) (product (product (constant (-2)) (constant p_B)) q_y)).value s = (plus (product (constant (2)) q_vx) (product (product (constant (-2)) (constant p_B)) q_y)).value t := by
    apply Signal.conserved (plus (product (constant (2)) q_vx) (product (product (constant (-2)) (constant p_B)) q_y)) ho hc _ hs ht
    intro u hu
    lab_discharge simp only [plus, product, raised, constant, param, reciprocal, Nat.reduceSub, Nat.cast_ofNat, h_x u hu, h_y u hu, h_vx u hu, h_vy u hu]
  exact ⟨c1, c2, c3, c4⟩

end Generated

#print axioms Generated.conservation
#print axioms Generated.variation
