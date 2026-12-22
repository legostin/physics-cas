-- Generated for the final ODE in normalized coordinates.
-- This theorem does not certify the metric, parameter fit or independence.
import PhysicsCAS.Lab
open PhysicsCAS PhysicsCAS.Signal PhysicsCAS.Lab
namespace Generated
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
variable {I : Set ℝ}

theorem conservation
    (p_G p_K p_M p_Q p_m p_q : ℝ)
    (ho : IsOpen I)
    (hc : IsPreconnected I)
    (q_x q_y q_vx q_vy q_r : Curve I)
    (hne0 : ∀ u ∈ I, p_M ≠ 0)
    (hne1 : ∀ u ∈ I, p_m ≠ 0)
    (hne2 : ∀ u ∈ I, (q_r.value u) ≠ 0)
    (h_x : ∀ u ∈ I, q_x.rate u = (q_vx.value u))
    (h_y : ∀ u ∈ I, q_y.rate u = (q_vy.value u))
    (h_vx : ∀ u ∈ I, q_vx.rate u = (((q_x.value u) * (((q_r.value u)⁻¹) ^ 3)) * ((((((-1 : ℝ) * p_G) * p_M) + (((-1 : ℝ) * p_G) * p_m)) + (((p_K * p_Q) * p_q) * (p_M⁻¹))) + (((p_K * p_Q) * p_q) * (p_m⁻¹)))))
    (h_vy : ∀ u ∈ I, q_vy.rate u = (((q_y.value u) * (((q_r.value u)⁻¹) ^ 3)) * ((((((-1 : ℝ) * p_G) * p_M) + (((-1 : ℝ) * p_G) * p_m)) + (((p_K * p_Q) * p_q) * (p_M⁻¹))) + (((p_K * p_Q) * p_q) * (p_m⁻¹)))))
    (hr : ∀ u ∈ I, q_r.value u ^ 2 = (((q_x.value u) ^ 2) + ((q_y.value u) ^ 2)))
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    (plus (product q_vx q_y) (product (product (constant (-1)) q_vy) q_x)).value s = (plus (product q_vx q_y) (product (product (constant (-1)) q_vy) q_x)).value t ∧
    (plus (plus (product (constant (-1)) (raised q_vx 2)) (product (constant (-1)) (raised q_vy 2))) (product (reciprocal q_r hne2) (plus (plus (plus (product (product (constant (2)) (constant p_G)) (constant p_M)) (product (product (constant (2)) (constant p_G)) (constant p_m))) (product (product (product (product (constant (-2)) (constant p_K)) (constant p_Q)) (constant p_q)) (reciprocal (constant p_M) hne0))) (product (product (product (product (constant (-2)) (constant p_K)) (constant p_Q)) (constant p_q)) (reciprocal (constant p_m) hne1))))).value s = (plus (plus (product (constant (-1)) (raised q_vx 2)) (product (constant (-1)) (raised q_vy 2))) (product (reciprocal q_r hne2) (plus (plus (plus (product (product (constant (2)) (constant p_G)) (constant p_M)) (product (product (constant (2)) (constant p_G)) (constant p_m))) (product (product (product (product (constant (-2)) (constant p_K)) (constant p_Q)) (constant p_q)) (reciprocal (constant p_M) hne0))) (product (product (product (product (constant (-2)) (constant p_K)) (constant p_Q)) (constant p_q)) (reciprocal (constant p_m) hne1))))).value t ∧
    (plus (plus (product (product (constant (-1)) q_x) (raised q_vy 2)) (product (product q_vx q_vy) q_y)) (product (product q_x (reciprocal q_r hne2)) (plus (plus (plus (product (constant p_G) (constant p_M)) (product (constant p_G) (constant p_m))) (product (product (product (product (constant (-1)) (constant p_K)) (constant p_Q)) (constant p_q)) (reciprocal (constant p_M) hne0))) (product (product (product (product (constant (-1)) (constant p_K)) (constant p_Q)) (constant p_q)) (reciprocal (constant p_m) hne1))))).value s = (plus (plus (product (product (constant (-1)) q_x) (raised q_vy 2)) (product (product q_vx q_vy) q_y)) (product (product q_x (reciprocal q_r hne2)) (plus (plus (plus (product (constant p_G) (constant p_M)) (product (constant p_G) (constant p_m))) (product (product (product (product (constant (-1)) (constant p_K)) (constant p_Q)) (constant p_q)) (reciprocal (constant p_M) hne0))) (product (product (product (product (constant (-1)) (constant p_K)) (constant p_Q)) (constant p_q)) (reciprocal (constant p_m) hne1))))).value t ∧
    (plus (plus (product (product (constant (-1)) q_y) (raised q_vx 2)) (product (product q_vx q_vy) q_x)) (product (product q_y (reciprocal q_r hne2)) (plus (plus (plus (product (constant p_G) (constant p_M)) (product (constant p_G) (constant p_m))) (product (product (product (product (constant (-1)) (constant p_K)) (constant p_Q)) (constant p_q)) (reciprocal (constant p_M) hne0))) (product (product (product (product (constant (-1)) (constant p_K)) (constant p_Q)) (constant p_q)) (reciprocal (constant p_m) hne1))))).value s = (plus (plus (product (product (constant (-1)) q_y) (raised q_vx 2)) (product (product q_vx q_vy) q_x)) (product (product q_y (reciprocal q_r hne2)) (plus (plus (plus (product (constant p_G) (constant p_M)) (product (constant p_G) (constant p_m))) (product (product (product (product (constant (-1)) (constant p_K)) (constant p_Q)) (constant p_q)) (reciprocal (constant p_M) hne0))) (product (product (product (product (constant (-1)) (constant p_K)) (constant p_Q)) (constant p_q)) (reciprocal (constant p_m) hne1))))).value t := by
  have radial : ∀ u ∈ I, q_r.rate u = (q_x.value u * q_x.rate u + q_y.value u * q_y.rate u) / q_r.value u := by
    intro u hu
    have hd := rate_eq (raised q_r 2) (plus (raised q_x 2) (raised q_y 2)) ho hr hu
    simp only [plus, product, raised, constant, param, reciprocal, Nat.reduceSub, Nat.cast_ofNat] at hd
    apply (eq_div_iff (hne2 u hu)).2
    linear_combination hd / 2
  have c1 : (plus (product q_vx q_y) (product (product (constant (-1)) q_vy) q_x)).value s = (plus (product q_vx q_y) (product (product (constant (-1)) q_vy) q_x)).value t := by
    apply Signal.conserved (plus (product q_vx q_y) (product (product (constant (-1)) q_vy) q_x)) ho hc _ hs ht
    intro u hu
    have nz0 := hne0 u hu
    have nz1 := hne1 u hu
    have nz2 := hne2 u hu
    lab_discharge simp only [plus, product, raised, constant, param, reciprocal, Nat.reduceSub, Nat.cast_ofNat, radial u hu, h_x u hu, h_y u hu, h_vx u hu, h_vy u hu]
  have c2 : (plus (plus (product (constant (-1)) (raised q_vx 2)) (product (constant (-1)) (raised q_vy 2))) (product (reciprocal q_r hne2) (plus (plus (plus (product (product (constant (2)) (constant p_G)) (constant p_M)) (product (product (constant (2)) (constant p_G)) (constant p_m))) (product (product (product (product (constant (-2)) (constant p_K)) (constant p_Q)) (constant p_q)) (reciprocal (constant p_M) hne0))) (product (product (product (product (constant (-2)) (constant p_K)) (constant p_Q)) (constant p_q)) (reciprocal (constant p_m) hne1))))).value s = (plus (plus (product (constant (-1)) (raised q_vx 2)) (product (constant (-1)) (raised q_vy 2))) (product (reciprocal q_r hne2) (plus (plus (plus (product (product (constant (2)) (constant p_G)) (constant p_M)) (product (product (constant (2)) (constant p_G)) (constant p_m))) (product (product (product (product (constant (-2)) (constant p_K)) (constant p_Q)) (constant p_q)) (reciprocal (constant p_M) hne0))) (product (product (product (product (constant (-2)) (constant p_K)) (constant p_Q)) (constant p_q)) (reciprocal (constant p_m) hne1))))).value t := by
    apply Signal.conserved (plus (plus (product (constant (-1)) (raised q_vx 2)) (product (constant (-1)) (raised q_vy 2))) (product (reciprocal q_r hne2) (plus (plus (plus (product (product (constant (2)) (constant p_G)) (constant p_M)) (product (product (constant (2)) (constant p_G)) (constant p_m))) (product (product (product (product (constant (-2)) (constant p_K)) (constant p_Q)) (constant p_q)) (reciprocal (constant p_M) hne0))) (product (product (product (product (constant (-2)) (constant p_K)) (constant p_Q)) (constant p_q)) (reciprocal (constant p_m) hne1))))) ho hc _ hs ht
    intro u hu
    have nz0 := hne0 u hu
    have nz1 := hne1 u hu
    have nz2 := hne2 u hu
    lab_discharge simp only [plus, product, raised, constant, param, reciprocal, Nat.reduceSub, Nat.cast_ofNat, radial u hu, h_x u hu, h_y u hu, h_vx u hu, h_vy u hu]
  have c3 : (plus (plus (product (product (constant (-1)) q_x) (raised q_vy 2)) (product (product q_vx q_vy) q_y)) (product (product q_x (reciprocal q_r hne2)) (plus (plus (plus (product (constant p_G) (constant p_M)) (product (constant p_G) (constant p_m))) (product (product (product (product (constant (-1)) (constant p_K)) (constant p_Q)) (constant p_q)) (reciprocal (constant p_M) hne0))) (product (product (product (product (constant (-1)) (constant p_K)) (constant p_Q)) (constant p_q)) (reciprocal (constant p_m) hne1))))).value s = (plus (plus (product (product (constant (-1)) q_x) (raised q_vy 2)) (product (product q_vx q_vy) q_y)) (product (product q_x (reciprocal q_r hne2)) (plus (plus (plus (product (constant p_G) (constant p_M)) (product (constant p_G) (constant p_m))) (product (product (product (product (constant (-1)) (constant p_K)) (constant p_Q)) (constant p_q)) (reciprocal (constant p_M) hne0))) (product (product (product (product (constant (-1)) (constant p_K)) (constant p_Q)) (constant p_q)) (reciprocal (constant p_m) hne1))))).value t := by
    apply Signal.conserved (plus (plus (product (product (constant (-1)) q_x) (raised q_vy 2)) (product (product q_vx q_vy) q_y)) (product (product q_x (reciprocal q_r hne2)) (plus (plus (plus (product (constant p_G) (constant p_M)) (product (constant p_G) (constant p_m))) (product (product (product (product (constant (-1)) (constant p_K)) (constant p_Q)) (constant p_q)) (reciprocal (constant p_M) hne0))) (product (product (product (product (constant (-1)) (constant p_K)) (constant p_Q)) (constant p_q)) (reciprocal (constant p_m) hne1))))) ho hc _ hs ht
    intro u hu
    have nz0 := hne0 u hu
    have nz1 := hne1 u hu
    have nz2 := hne2 u hu
    simp only [plus, product, raised, constant, param, reciprocal, Nat.reduceSub, Nat.cast_ofNat, radial u hu, h_x u hu, h_y u hu, h_vx u hu, h_vy u hu]
    linear_combination (norm := (field_simp <;> ring)) (((((((-1 : ℝ) * (q_vx.value u)) * (p_M⁻¹)) * (p_m⁻¹)) * (((q_r.value u)⁻¹) ^ 3)) * (p_M + p_m)) * (((p_K * p_Q) * p_q) + ((((-1 : ℝ) * p_G) * p_M) * p_m))) * hr u hu
  have c4 : (plus (plus (product (product (constant (-1)) q_y) (raised q_vx 2)) (product (product q_vx q_vy) q_x)) (product (product q_y (reciprocal q_r hne2)) (plus (plus (plus (product (constant p_G) (constant p_M)) (product (constant p_G) (constant p_m))) (product (product (product (product (constant (-1)) (constant p_K)) (constant p_Q)) (constant p_q)) (reciprocal (constant p_M) hne0))) (product (product (product (product (constant (-1)) (constant p_K)) (constant p_Q)) (constant p_q)) (reciprocal (constant p_m) hne1))))).value s = (plus (plus (product (product (constant (-1)) q_y) (raised q_vx 2)) (product (product q_vx q_vy) q_x)) (product (product q_y (reciprocal q_r hne2)) (plus (plus (plus (product (constant p_G) (constant p_M)) (product (constant p_G) (constant p_m))) (product (product (product (product (constant (-1)) (constant p_K)) (constant p_Q)) (constant p_q)) (reciprocal (constant p_M) hne0))) (product (product (product (product (constant (-1)) (constant p_K)) (constant p_Q)) (constant p_q)) (reciprocal (constant p_m) hne1))))).value t := by
    apply Signal.conserved (plus (plus (product (product (constant (-1)) q_y) (raised q_vx 2)) (product (product q_vx q_vy) q_x)) (product (product q_y (reciprocal q_r hne2)) (plus (plus (plus (product (constant p_G) (constant p_M)) (product (constant p_G) (constant p_m))) (product (product (product (product (constant (-1)) (constant p_K)) (constant p_Q)) (constant p_q)) (reciprocal (constant p_M) hne0))) (product (product (product (product (constant (-1)) (constant p_K)) (constant p_Q)) (constant p_q)) (reciprocal (constant p_m) hne1))))) ho hc _ hs ht
    intro u hu
    have nz0 := hne0 u hu
    have nz1 := hne1 u hu
    have nz2 := hne2 u hu
    simp only [plus, product, raised, constant, param, reciprocal, Nat.reduceSub, Nat.cast_ofNat, radial u hu, h_x u hu, h_y u hu, h_vx u hu, h_vy u hu]
    linear_combination (norm := (field_simp <;> ring)) (((((((-1 : ℝ) * (q_vy.value u)) * (p_M⁻¹)) * (p_m⁻¹)) * (((q_r.value u)⁻¹) ^ 3)) * (p_M + p_m)) * (((p_K * p_Q) * p_q) + ((((-1 : ℝ) * p_G) * p_M) * p_m))) * hr u hu
  exact ⟨c1, c2, c3, c4⟩

end Generated

#print axioms Generated.conservation
