-- Generated for the final ODE in normalized coordinates.
-- This theorem does not certify the metric, parameter fit or independence.
import PhysicsCAS.Lab
open PhysicsCAS PhysicsCAS.Signal PhysicsCAS.Lab
namespace Generated
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
variable {I : Set ℝ}

theorem conservation
    (p_g p_h p_mu : ℝ)
    (ho : IsOpen I)
    (hc : IsPreconnected I)
    (q_x q_y q_z q_vx q_vy q_vz q_r : Curve I)
    (hne0 : ∀ u ∈ I, (q_r.value u) ≠ 0)
    (h_x : ∀ u ∈ I, q_x.rate u = (q_vx.value u))
    (h_y : ∀ u ∈ I, q_y.rate u = (q_vy.value u))
    (h_z : ∀ u ∈ I, q_z.rate u = (q_vz.value u))
    (h_vx : ∀ u ∈ I, q_vx.rate u = ((((p_g * (((q_r.value u)⁻¹) ^ 3)) * (((q_vy.value u) * (q_z.value u)) + (((-1 : ℝ) * (q_vz.value u)) * (q_y.value u)))) + ((p_h * (q_x.value u)) * (((q_r.value u)⁻¹) ^ 4))) + ((((-1 : ℝ) * p_mu) * (q_x.value u)) * (((q_r.value u)⁻¹) ^ 3))))
    (h_vy : ∀ u ∈ I, q_vy.rate u = ((((p_g * (((q_r.value u)⁻¹) ^ 3)) * (((q_vz.value u) * (q_x.value u)) + (((-1 : ℝ) * (q_vx.value u)) * (q_z.value u)))) + ((p_h * (q_y.value u)) * (((q_r.value u)⁻¹) ^ 4))) + ((((-1 : ℝ) * p_mu) * (q_y.value u)) * (((q_r.value u)⁻¹) ^ 3))))
    (h_vz : ∀ u ∈ I, q_vz.rate u = ((((p_g * (((q_r.value u)⁻¹) ^ 3)) * (((q_vx.value u) * (q_y.value u)) + (((-1 : ℝ) * (q_vy.value u)) * (q_x.value u)))) + ((p_h * (q_z.value u)) * (((q_r.value u)⁻¹) ^ 4))) + ((((-1 : ℝ) * p_mu) * (q_z.value u)) * (((q_r.value u)⁻¹) ^ 3))))
    (hr : ∀ u ∈ I, q_r.value u ^ 2 = ((((q_x.value u) ^ 2) + ((q_y.value u) ^ 2)) + ((q_z.value u) ^ 2)))
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    (plus (plus (plus (plus (raised q_vx 2) (raised q_vy 2)) (raised q_vz 2)) (product (constant p_h) (raised (reciprocal q_r hne0) 2))) (product (product (constant (-2)) (constant p_mu)) (reciprocal q_r hne0))).value s = (plus (plus (plus (plus (raised q_vx 2) (raised q_vy 2)) (raised q_vz 2)) (product (constant p_h) (raised (reciprocal q_r hne0) 2))) (product (product (constant (-2)) (constant p_mu)) (reciprocal q_r hne0))).value t ∧
    (plus (plus (product q_vy q_z) (product (product (constant (-1)) q_vz) q_y)) (product (product (constant p_g) q_x) (reciprocal q_r hne0))).value s = (plus (plus (product q_vy q_z) (product (product (constant (-1)) q_vz) q_y)) (product (product (constant p_g) q_x) (reciprocal q_r hne0))).value t ∧
    (plus (plus (product q_vz q_x) (product (product (constant (-1)) q_vx) q_z)) (product (product (constant p_g) q_y) (reciprocal q_r hne0))).value s = (plus (plus (product q_vz q_x) (product (product (constant (-1)) q_vx) q_z)) (product (product (constant p_g) q_y) (reciprocal q_r hne0))).value t ∧
    (plus (plus (product q_vx q_y) (product (product (constant (-1)) q_vy) q_x)) (product (product (constant p_g) q_z) (reciprocal q_r hne0))).value s = (plus (plus (product q_vx q_y) (product (product (constant (-1)) q_vy) q_x)) (product (product (constant p_g) q_z) (reciprocal q_r hne0))).value t := by
  have radial : ∀ u ∈ I, q_r.rate u = (q_x.value u * q_x.rate u + q_y.value u * q_y.rate u + q_z.value u * q_z.rate u) / q_r.value u := by
    intro u hu
    have hd := rate_eq (raised q_r 2) (plus (plus (raised q_x 2) (raised q_y 2)) (raised q_z 2)) ho hr hu
    simp only [plus, product, raised, constant, param, reciprocal, Nat.reduceSub, Nat.cast_ofNat] at hd
    apply (eq_div_iff (hne0 u hu)).2
    linear_combination hd / 2
  have c1 : (plus (plus (plus (plus (raised q_vx 2) (raised q_vy 2)) (raised q_vz 2)) (product (constant p_h) (raised (reciprocal q_r hne0) 2))) (product (product (constant (-2)) (constant p_mu)) (reciprocal q_r hne0))).value s = (plus (plus (plus (plus (raised q_vx 2) (raised q_vy 2)) (raised q_vz 2)) (product (constant p_h) (raised (reciprocal q_r hne0) 2))) (product (product (constant (-2)) (constant p_mu)) (reciprocal q_r hne0))).value t := by
    apply Signal.conserved (plus (plus (plus (plus (raised q_vx 2) (raised q_vy 2)) (raised q_vz 2)) (product (constant p_h) (raised (reciprocal q_r hne0) 2))) (product (product (constant (-2)) (constant p_mu)) (reciprocal q_r hne0))) ho hc _ hs ht
    intro u hu
    have nz0 := hne0 u hu
    lab_discharge simp only [plus, product, raised, constant, param, reciprocal, Nat.reduceSub, Nat.cast_ofNat, radial u hu, h_x u hu, h_y u hu, h_z u hu, h_vx u hu, h_vy u hu, h_vz u hu]
  have c2 : (plus (plus (product q_vy q_z) (product (product (constant (-1)) q_vz) q_y)) (product (product (constant p_g) q_x) (reciprocal q_r hne0))).value s = (plus (plus (product q_vy q_z) (product (product (constant (-1)) q_vz) q_y)) (product (product (constant p_g) q_x) (reciprocal q_r hne0))).value t := by
    apply Signal.conserved (plus (plus (product q_vy q_z) (product (product (constant (-1)) q_vz) q_y)) (product (product (constant p_g) q_x) (reciprocal q_r hne0))) ho hc _ hs ht
    intro u hu
    have nz0 := hne0 u hu
    simp only [plus, product, raised, constant, param, reciprocal, Nat.reduceSub, Nat.cast_ofNat, radial u hu, h_x u hu, h_y u hu, h_z u hu, h_vx u hu, h_vy u hu, h_vz u hu]
    linear_combination (norm := (field_simp <;> ring)) ((p_g * (q_vx.value u)) * (((q_r.value u)⁻¹) ^ 3)) * hr u hu
  have c3 : (plus (plus (product q_vz q_x) (product (product (constant (-1)) q_vx) q_z)) (product (product (constant p_g) q_y) (reciprocal q_r hne0))).value s = (plus (plus (product q_vz q_x) (product (product (constant (-1)) q_vx) q_z)) (product (product (constant p_g) q_y) (reciprocal q_r hne0))).value t := by
    apply Signal.conserved (plus (plus (product q_vz q_x) (product (product (constant (-1)) q_vx) q_z)) (product (product (constant p_g) q_y) (reciprocal q_r hne0))) ho hc _ hs ht
    intro u hu
    have nz0 := hne0 u hu
    simp only [plus, product, raised, constant, param, reciprocal, Nat.reduceSub, Nat.cast_ofNat, radial u hu, h_x u hu, h_y u hu, h_z u hu, h_vx u hu, h_vy u hu, h_vz u hu]
    linear_combination (norm := (field_simp <;> ring)) ((p_g * (q_vy.value u)) * (((q_r.value u)⁻¹) ^ 3)) * hr u hu
  have c4 : (plus (plus (product q_vx q_y) (product (product (constant (-1)) q_vy) q_x)) (product (product (constant p_g) q_z) (reciprocal q_r hne0))).value s = (plus (plus (product q_vx q_y) (product (product (constant (-1)) q_vy) q_x)) (product (product (constant p_g) q_z) (reciprocal q_r hne0))).value t := by
    apply Signal.conserved (plus (plus (product q_vx q_y) (product (product (constant (-1)) q_vy) q_x)) (product (product (constant p_g) q_z) (reciprocal q_r hne0))) ho hc _ hs ht
    intro u hu
    have nz0 := hne0 u hu
    simp only [plus, product, raised, constant, param, reciprocal, Nat.reduceSub, Nat.cast_ofNat, radial u hu, h_x u hu, h_y u hu, h_z u hu, h_vx u hu, h_vy u hu, h_vz u hu]
    linear_combination (norm := (field_simp <;> ring)) ((p_g * (q_vz.value u)) * (((q_r.value u)⁻¹) ^ 3)) * hr u hu
  exact ⟨c1, c2, c3, c4⟩

end Generated

#print axioms Generated.conservation
