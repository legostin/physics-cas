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

theorem localBalance (p_u_t p_u_t_t p_u_t_x p_u_x p_u_x_x : ℝ) :
    (plus (product (probe (1/3) 0) (raised (probe p_u_x p_u_t_x) 2)) (product (probe (1/12) 0) (raised (probe p_u_t p_u_t_t) 2))).rate 0 + (product (product (probe (-2/3) 0) (probe p_u_t p_u_t_x)) (probe p_u_x p_u_x_x)).rate 0 = ((-1 : ℝ) * p_u_t) * (((-1/6 : ℝ) * p_u_t_t) + ((2/3 : ℝ) * p_u_x_x)) ∧
    (product (product (probe (1/6) 0) (probe p_u_t p_u_t_t)) (probe p_u_x p_u_t_x)).rate 0 + (plus (product (probe (-1/3) 0) (raised (probe p_u_x p_u_x_x) 2)) (product (probe (-1/12) 0) (raised (probe p_u_t p_u_t_x) 2))).rate 0 = ((-1 : ℝ) * p_u_x) * (((-1/6 : ℝ) * p_u_t_t) + ((2/3 : ℝ) * p_u_x_x)) ∧
    (product (probe (-1) 0) (probe p_u_t p_u_t_t)).rate 0 + (product (probe (4) 0) (probe p_u_x p_u_x_x)).rate 0 = (6 : ℝ) * (((-1/6 : ℝ) * p_u_t_t) + ((2/3 : ℝ) * p_u_x_x)) ∧
    (plus (raised (probe p_u_t p_u_t_t) 2) (product (probe (4) 0) (raised (probe p_u_x p_u_t_x) 2))).rate 0 + (product (product (probe (-8) 0) (probe p_u_t p_u_t_x)) (probe p_u_x p_u_x_x)).rate 0 = ((-12 : ℝ) * p_u_t) * (((-1/6 : ℝ) * p_u_t_t) + ((2/3 : ℝ) * p_u_x_x)) ∧
    (product (product (probe (-2) 0) (probe p_u_t p_u_t_t)) (probe p_u_x p_u_t_x)).rate 0 + (plus (raised (probe p_u_t p_u_t_x) 2) (product (probe (4) 0) (raised (probe p_u_x p_u_x_x) 2))).rate 0 = ((12 : ℝ) * p_u_x) * (((-1/6 : ℝ) * p_u_t_t) + ((2/3 : ℝ) * p_u_x_x)) := by
  constructor
  · check_divergence
  constructor
  · check_divergence
  constructor
  · check_divergence
  constructor
  · check_divergence
  check_divergence

-- Necessary conditions from the selected coefficient rows of the reduced divergence.
-- The translation from the PDE to these rows is a separate symbolic computation.
theorem currentConstraints  (w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 : ℝ)
    (hne : (16 : ℝ) ≠ 0)
    (h1 : (1 : ℝ) * w1 = 0)
    (h2 : (1 : ℝ) * w2 = 0)
    (h3 : (2 : ℝ) * w7 = 0)
    (h4 : (2 : ℝ) * w8 = 0)
    (h5 : (1 : ℝ) * w9 = 0)
    (h6 : (1 : ℝ) * w12 = 0)
    (h7 : (4 : ℝ) * w3 + (1 : ℝ) * w6 = 0)
    (h8 : (1 : ℝ) * w4 + (1 : ℝ) * w5 = 0)
    (h9 : (1 : ℝ) * w10 + (1 : ℝ) * w11 = 0)
    (h10 : (8 : ℝ) * w13 + (1 : ℝ) * w16 = 0)
    (h11 : (2 : ℝ) * w14 + (1 : ℝ) * w15 = 0)
    (h12 : (4 : ℝ) * w15 + (2 : ℝ) * w18 = 0)
    (h13 : (1 : ℝ) * w16 + (2 : ℝ) * w17 = 0) :
    w18 = (4 : ℝ) * w14 ∧
    w17 = (4 : ℝ) * w13 ∧
    w16 = (-8 : ℝ) * w13 ∧
    w15 = (-2 : ℝ) * w14 ∧
    w12 = 0 ∧
    w11 = (-1 : ℝ) * w10 ∧
    w9 = 0 ∧
    w8 = 0 ∧
    w7 = 0 ∧
    w6 = (-4 : ℝ) * w3 ∧
    w5 = (-1 : ℝ) * w4 ∧
    w2 = 0 ∧
    w1 = 0 := by
  constructor
  · apply mul_left_cancel₀ hne
    linear_combination (-32 : ℝ) * h11 + (8 : ℝ) * h12
  constructor
  · apply mul_left_cancel₀ hne
    linear_combination (-8 : ℝ) * h10 + (8 : ℝ) * h13
  constructor
  · apply mul_left_cancel₀ hne
    linear_combination (16 : ℝ) * h10
  constructor
  · apply mul_left_cancel₀ hne
    linear_combination (16 : ℝ) * h11
  constructor
  · apply mul_left_cancel₀ hne
    linear_combination (16 : ℝ) * h6
  constructor
  · apply mul_left_cancel₀ hne
    linear_combination (16 : ℝ) * h9
  constructor
  · apply mul_left_cancel₀ hne
    linear_combination (16 : ℝ) * h5
  constructor
  · apply mul_left_cancel₀ hne
    linear_combination (8 : ℝ) * h4
  constructor
  · apply mul_left_cancel₀ hne
    linear_combination (8 : ℝ) * h3
  constructor
  · apply mul_left_cancel₀ hne
    linear_combination (16 : ℝ) * h7
  constructor
  · apply mul_left_cancel₀ hne
    linear_combination (16 : ℝ) * h8
  constructor
  · apply mul_left_cancel₀ hne
    linear_combination (16 : ℝ) * h2
  apply mul_left_cancel₀ hne
  linear_combination (16 : ℝ) * h1

end Generated

#print axioms Generated.localBalance
#print axioms Generated.currentConstraints
