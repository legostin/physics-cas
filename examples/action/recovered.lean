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
    (p_s : ℝ)
    (ho : IsOpen I)
    (q_x q_y q_vx q_vy q_r : Curve I)
    (hne0 : ∀ u ∈ I, (q_r.value u) ≠ 0)
    (hr : ∀ u ∈ I, q_r.value u ^ 2 = (((q_x.value u) ^ 2) + ((q_y.value u) ^ 2)))
    {u : ℝ} (hu : u ∈ I) :
    (plus (plus (plus (product (constant (1/2)) (raised q_vx 2)) (product (constant (1/2)) (raised q_vy 2))) (product (constant (-1)) (raised (reciprocal q_r hne0) 2))) (product (product (constant (-1)) (reciprocal q_r hne0)) (plus (constant (-5)) (constant p_s)))).rate u = (((((q_vx.value u) * (q_vx.rate u)) + ((q_vy.value u) * (q_vy.rate u))) + (((q_x.value u) * (((2 : ℝ) * (((q_r.value u)⁻¹) ^ 4)) + ((((q_r.value u)⁻¹) ^ 3) * ((-5 : ℝ) + p_s)))) * (q_x.rate u))) + (((q_y.value u) * (((2 : ℝ) * (((q_r.value u)⁻¹) ^ 4)) + ((((q_r.value u)⁻¹) ^ 3) * ((-5 : ℝ) + p_s)))) * (q_y.rate u))) ∧
    q_vx.rate u = ((q_x.value u) * (((2 : ℝ) * (((q_r.value u)⁻¹) ^ 4)) + ((((q_r.value u)⁻¹) ^ 3) * ((-5 : ℝ) + p_s)))) + (1 : ℝ) * ((q_vx.rate u) - (((((-5 : ℝ) * (q_x.value u)) * (((q_r.value u)⁻¹) ^ 3)) + (((2 : ℝ) * (q_x.value u)) * (((q_r.value u)⁻¹) ^ 4))) + ((p_s * (q_x.value u)) * (((q_r.value u)⁻¹) ^ 3)))) ∧
    q_vy.rate u = ((q_y.value u) * (((2 : ℝ) * (((q_r.value u)⁻¹) ^ 4)) + ((((q_r.value u)⁻¹) ^ 3) * ((-5 : ℝ) + p_s)))) + (1 : ℝ) * ((q_vy.rate u) - (((((-5 : ℝ) * (q_y.value u)) * (((q_r.value u)⁻¹) ^ 3)) + (((2 : ℝ) * (q_y.value u)) * (((q_r.value u)⁻¹) ^ 4))) + ((p_s * (q_y.value u)) * (((q_r.value u)⁻¹) ^ 3)))) := by
  have radial : ∀ u ∈ I, q_r.rate u = (q_x.value u * q_x.rate u + q_y.value u * q_y.rate u) / q_r.value u := by
    intro u hu
    have hd := rate_eq (raised q_r 2) (plus (raised q_x 2) (raised q_y 2)) ho hr hu
    simp only [plus, product, raised, constant, param, reciprocal, Nat.reduceSub, Nat.cast_ofNat] at hd
    apply (eq_div_iff (hne0 u hu)).2
    linear_combination hd / 2
  have nz0 := hne0 u hu
  have v0 : (plus (plus (plus (product (constant (1/2)) (raised q_vx 2)) (product (constant (1/2)) (raised q_vy 2))) (product (constant (-1)) (raised (reciprocal q_r hne0) 2))) (product (product (constant (-1)) (reciprocal q_r hne0)) (plus (constant (-5)) (constant p_s)))).rate u = (((((q_vx.value u) * (q_vx.rate u)) + ((q_vy.value u) * (q_vy.rate u))) + (((q_x.value u) * (((2 : ℝ) * (((q_r.value u)⁻¹) ^ 4)) + ((((q_r.value u)⁻¹) ^ 3) * ((-5 : ℝ) + p_s)))) * (q_x.rate u))) + (((q_y.value u) * (((2 : ℝ) * (((q_r.value u)⁻¹) ^ 4)) + ((((q_r.value u)⁻¹) ^ 3) * ((-5 : ℝ) + p_s)))) * (q_y.rate u))) := by
    lab_discharge (try simp only [plus, product, raised, constant, param, reciprocal, Nat.reduceSub, Nat.cast_ofNat, radial u hu])
  have v1 : q_vx.rate u = ((q_x.value u) * (((2 : ℝ) * (((q_r.value u)⁻¹) ^ 4)) + ((((q_r.value u)⁻¹) ^ 3) * ((-5 : ℝ) + p_s)))) + (1 : ℝ) * ((q_vx.rate u) - (((((-5 : ℝ) * (q_x.value u)) * (((q_r.value u)⁻¹) ^ 3)) + (((2 : ℝ) * (q_x.value u)) * (((q_r.value u)⁻¹) ^ 4))) + ((p_s * (q_x.value u)) * (((q_r.value u)⁻¹) ^ 3)))) := by
    lab_discharge (try simp only [plus, product, raised, constant, param, reciprocal, Nat.reduceSub, Nat.cast_ofNat, radial u hu])
  have v2 : q_vy.rate u = ((q_y.value u) * (((2 : ℝ) * (((q_r.value u)⁻¹) ^ 4)) + ((((q_r.value u)⁻¹) ^ 3) * ((-5 : ℝ) + p_s)))) + (1 : ℝ) * ((q_vy.rate u) - (((((-5 : ℝ) * (q_y.value u)) * (((q_r.value u)⁻¹) ^ 3)) + (((2 : ℝ) * (q_y.value u)) * (((q_r.value u)⁻¹) ^ 4))) + ((p_s * (q_y.value u)) * (((q_r.value u)⁻¹) ^ 3)))) := by
    lab_discharge (try simp only [plus, product, raised, constant, param, reciprocal, Nat.reduceSub, Nat.cast_ofNat, radial u hu])
  exact ⟨v0, v1, v2⟩

theorem conservation
    (p_s : ℝ)
    (ho : IsOpen I)
    (hc : IsPreconnected I)
    (q_x q_y q_vx q_vy q_r : Curve I)
    (hne0 : ∀ u ∈ I, (q_r.value u) ≠ 0)
    (h_x : ∀ u ∈ I, q_x.rate u = (q_vx.value u))
    (h_y : ∀ u ∈ I, q_y.rate u = (q_vy.value u))
    (h_vx : ∀ u ∈ I, q_vx.rate u = (((((-5 : ℝ) * (q_x.value u)) * (((q_r.value u)⁻¹) ^ 3)) + (((2 : ℝ) * (q_x.value u)) * (((q_r.value u)⁻¹) ^ 4))) + ((p_s * (q_x.value u)) * (((q_r.value u)⁻¹) ^ 3))))
    (h_vy : ∀ u ∈ I, q_vy.rate u = (((((-5 : ℝ) * (q_y.value u)) * (((q_r.value u)⁻¹) ^ 3)) + (((2 : ℝ) * (q_y.value u)) * (((q_r.value u)⁻¹) ^ 4))) + ((p_s * (q_y.value u)) * (((q_r.value u)⁻¹) ^ 3))))
    (hr : ∀ u ∈ I, q_r.value u ^ 2 = (((q_x.value u) ^ 2) + ((q_y.value u) ^ 2)))
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    (plus (plus (plus (plus (raised (reciprocal q_r hne0) 2) (product (constant (1/2)) (raised q_vx 2))) (product (constant (1/2)) (raised q_vy 2))) (product (constant (-5)) (reciprocal q_r hne0))) (product (constant p_s) (reciprocal q_r hne0))).value s = (plus (plus (plus (plus (raised (reciprocal q_r hne0) 2) (product (constant (1/2)) (raised q_vx 2))) (product (constant (1/2)) (raised q_vy 2))) (product (constant (-5)) (reciprocal q_r hne0))) (product (constant p_s) (reciprocal q_r hne0))).value t ∧
    (plus (product q_vy q_x) (product (product (constant (-1)) q_vx) q_y)).value s = (plus (product q_vy q_x) (product (product (constant (-1)) q_vx) q_y)).value t := by
  have radial : ∀ u ∈ I, q_r.rate u = (q_x.value u * q_x.rate u + q_y.value u * q_y.rate u) / q_r.value u := by
    intro u hu
    have hd := rate_eq (raised q_r 2) (plus (raised q_x 2) (raised q_y 2)) ho hr hu
    simp only [plus, product, raised, constant, param, reciprocal, Nat.reduceSub, Nat.cast_ofNat] at hd
    apply (eq_div_iff (hne0 u hu)).2
    linear_combination hd / 2
  have c1 : (plus (plus (plus (plus (raised (reciprocal q_r hne0) 2) (product (constant (1/2)) (raised q_vx 2))) (product (constant (1/2)) (raised q_vy 2))) (product (constant (-5)) (reciprocal q_r hne0))) (product (constant p_s) (reciprocal q_r hne0))).value s = (plus (plus (plus (plus (raised (reciprocal q_r hne0) 2) (product (constant (1/2)) (raised q_vx 2))) (product (constant (1/2)) (raised q_vy 2))) (product (constant (-5)) (reciprocal q_r hne0))) (product (constant p_s) (reciprocal q_r hne0))).value t := by
    apply Signal.conserved (plus (plus (plus (plus (raised (reciprocal q_r hne0) 2) (product (constant (1/2)) (raised q_vx 2))) (product (constant (1/2)) (raised q_vy 2))) (product (constant (-5)) (reciprocal q_r hne0))) (product (constant p_s) (reciprocal q_r hne0))) ho hc _ hs ht
    intro u hu
    have nz0 := hne0 u hu
    lab_discharge simp only [plus, product, raised, constant, param, reciprocal, Nat.reduceSub, Nat.cast_ofNat, radial u hu, h_x u hu, h_y u hu, h_vx u hu, h_vy u hu]
  have c2 : (plus (product q_vy q_x) (product (product (constant (-1)) q_vx) q_y)).value s = (plus (product q_vy q_x) (product (product (constant (-1)) q_vx) q_y)).value t := by
    apply Signal.conserved (plus (product q_vy q_x) (product (product (constant (-1)) q_vx) q_y)) ho hc _ hs ht
    intro u hu
    have nz0 := hne0 u hu
    lab_discharge simp only [plus, product, raised, constant, param, reciprocal, Nat.reduceSub, Nat.cast_ofNat, radial u hu, h_x u hu, h_y u hu, h_vx u hu, h_vy u hu]
  exact ⟨c1, c2⟩

end Generated

#print axioms Generated.conservation
#print axioms Generated.variation
