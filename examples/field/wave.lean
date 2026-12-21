-- Pointwise identities for arbitrary real field values and symmetric jets.
-- A probe changes every input along one axis at the corresponding jet rate.
import PhysicsCAS.Lab

open PhysicsCAS PhysicsCAS.Signal PhysicsCAS.Lab
noncomputable section
namespace Generated
set_option maxHeartbeats 16000000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

def probe (x dx : ℝ) : Curve Set.univ :=
  ⟨fun t => x + t * dx, fun _ => dx, fun t _ => by
    have h := (hasDerivAt_id' t).mul_const dx
    rw [one_mul] at h
    exact h.const_add x⟩

local macro "check_divergence" : tactic =>
  `(tactic| (simp only [probe, product, plus, raised, zero_mul, add_zero, Nat.reduceSub, Nat.cast_ofNat] <;> ring1))

theorem localBalance (p_m p_u p_u_t p_u_t_t p_u_t_x p_u_x p_u_x_x : ℝ) :
    (plus (plus (product (probe (1/2) 0) (raised (probe p_u_t p_u_t_t) 2)) (product (probe (1/2) 0) (raised (probe p_u_x p_u_t_x) 2))) (product (product (probe (1/2) 0) (raised (probe p_m (0 : ℝ)) 2)) (raised (probe p_u p_u_t) 2))).rate 0 + (product (product (probe (-1) 0) (probe p_u_t p_u_t_x)) (probe p_u_x p_u_x_x)).rate 0 = ((-1 : ℝ) * p_u_t) * ((p_u_x_x + ((-1 : ℝ) * p_u_t_t)) + (((-1 : ℝ) * p_u) * (p_m ^ 2))) ∧
    (product (probe p_u_t p_u_t_t) (probe p_u_x p_u_t_x)).rate 0 + (plus (plus (product (probe (-1/2) 0) (raised (probe p_u_t p_u_t_x) 2)) (product (probe (-1/2) 0) (raised (probe p_u_x p_u_x_x) 2))) (product (product (probe (1/2) 0) (raised (probe p_m (0 : ℝ)) 2)) (raised (probe p_u p_u_x) 2))).rate 0 = ((-1 : ℝ) * p_u_x) * ((p_u_x_x + ((-1 : ℝ) * p_u_t_t)) + (((-1 : ℝ) * p_u) * (p_m ^ 2))) ∧
    (plus (plus (raised (probe p_u_t p_u_t_t) 2) (raised (probe p_u_x p_u_t_x) 2)) (product (raised (probe p_m (0 : ℝ)) 2) (raised (probe p_u p_u_t) 2))).rate 0 + (product (product (probe (-2) 0) (probe p_u_t p_u_t_x)) (probe p_u_x p_u_x_x)).rate 0 = ((-2 : ℝ) * p_u_t) * ((p_u_x_x + ((-1 : ℝ) * p_u_t_t)) + (((-1 : ℝ) * p_u) * (p_m ^ 2))) ∧
    (product (product (probe (-2) 0) (probe p_u_t p_u_t_t)) (probe p_u_x p_u_t_x)).rate 0 + (plus (plus (raised (probe p_u_t p_u_t_x) 2) (raised (probe p_u_x p_u_x_x) 2)) (product (product (probe (-1) 0) (raised (probe p_m (0 : ℝ)) 2)) (raised (probe p_u p_u_x) 2))).rate 0 = ((2 : ℝ) * p_u_x) * ((p_u_x_x + ((-1 : ℝ) * p_u_t_t)) + (((-1 : ℝ) * p_u) * (p_m ^ 2))) := by
  constructor
  · check_divergence
  constructor
  · check_divergence
  constructor
  · check_divergence
  check_divergence

-- Necessary conditions from the selected coefficient rows of the reduced divergence.
-- The translation from the PDE to these rows is a separate symbolic computation.
theorem currentConstraints (p_m : ℝ) (w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 : ℝ)
    (h1 : (1 : ℝ) * w1 = 0)
    (h2 : (1 : ℝ) * w2 = 0)
    (h3 : (1 : ℝ) * w9 = 0)
    (h4 : (1 : ℝ) * w12 = 0)
    (h5 : ((-1 : ℝ) * (p_m ^ 2)) * w3 = 0)
    (h6 : (1 : ℝ) * w3 + (1 : ℝ) * w6 = 0)
    (h7 : (1 : ℝ) * w4 + (1 : ℝ) * w5 = 0)
    (h8 : (1 : ℝ) * w10 + (1 : ℝ) * w11 = 0)
    (h9 : (2 : ℝ) * w13 + (1 : ℝ) * w16 = 0)
    (h10 : (2 : ℝ) * w14 + (1 : ℝ) * w15 = 0)
    (h11 : (1 : ℝ) * w15 + (2 : ℝ) * w18 = 0)
    (h12 : (1 : ℝ) * w16 + (2 : ℝ) * w17 = 0)
    (h13 : (2 : ℝ) * w8 + ((-1 : ℝ) * (p_m ^ 2)) * w15 = 0)
    (h14 : (2 : ℝ) * w7 + ((-2 : ℝ) * (p_m ^ 2)) * w13 = 0) :
    ((16 : ℝ) * (p_m ^ 6)) * w18 = ((-16 : ℝ) * (p_m ^ 4)) * w8 ∧
    ((16 : ℝ) * (p_m ^ 6)) * w17 = ((16 : ℝ) * (p_m ^ 4)) * w7 ∧
    ((16 : ℝ) * (p_m ^ 6)) * w16 = ((-32 : ℝ) * (p_m ^ 4)) * w7 ∧
    ((16 : ℝ) * (p_m ^ 6)) * w15 = ((32 : ℝ) * (p_m ^ 4)) * w8 ∧
    ((16 : ℝ) * (p_m ^ 6)) * w14 = ((-16 : ℝ) * (p_m ^ 4)) * w8 ∧
    ((16 : ℝ) * (p_m ^ 6)) * w13 = ((16 : ℝ) * (p_m ^ 4)) * w7 ∧
    ((16 : ℝ) * (p_m ^ 6)) * w12 = 0 ∧
    ((16 : ℝ) * (p_m ^ 6)) * w11 = ((-16 : ℝ) * (p_m ^ 6)) * w10 ∧
    ((16 : ℝ) * (p_m ^ 6)) * w9 = 0 ∧
    ((16 : ℝ) * (p_m ^ 6)) * w6 = 0 ∧
    ((16 : ℝ) * (p_m ^ 6)) * w5 = ((-16 : ℝ) * (p_m ^ 6)) * w4 ∧
    ((16 : ℝ) * (p_m ^ 6)) * w3 = 0 ∧
    ((16 : ℝ) * (p_m ^ 6)) * w2 = 0 ∧
    ((16 : ℝ) * (p_m ^ 6)) * w1 = 0 := by
  constructor
  · linear_combination ((8 : ℝ) * (p_m ^ 6)) * h11 + ((8 : ℝ) * (p_m ^ 4)) * h13
  constructor
  · linear_combination ((-8 : ℝ) * (p_m ^ 6)) * h9 + ((8 : ℝ) * (p_m ^ 6)) * h12 + ((-8 : ℝ) * (p_m ^ 4)) * h14
  constructor
  · linear_combination ((16 : ℝ) * (p_m ^ 6)) * h9 + ((16 : ℝ) * (p_m ^ 4)) * h14
  constructor
  · linear_combination ((-16 : ℝ) * (p_m ^ 4)) * h13
  constructor
  · linear_combination ((8 : ℝ) * (p_m ^ 6)) * h10 + ((8 : ℝ) * (p_m ^ 4)) * h13
  constructor
  · linear_combination ((-8 : ℝ) * (p_m ^ 4)) * h14
  constructor
  · linear_combination ((16 : ℝ) * (p_m ^ 6)) * h4
  constructor
  · linear_combination ((16 : ℝ) * (p_m ^ 6)) * h8
  constructor
  · linear_combination ((16 : ℝ) * (p_m ^ 6)) * h3
  constructor
  · linear_combination ((16 : ℝ) * (p_m ^ 4)) * h5 + ((16 : ℝ) * (p_m ^ 6)) * h6
  constructor
  · linear_combination ((16 : ℝ) * (p_m ^ 6)) * h7
  constructor
  · linear_combination ((-16 : ℝ) * (p_m ^ 4)) * h5
  constructor
  · linear_combination ((16 : ℝ) * (p_m ^ 6)) * h2
  linear_combination ((16 : ℝ) * (p_m ^ 6)) * h1

end Generated

#print axioms Generated.localBalance
#print axioms Generated.currentConstraints
