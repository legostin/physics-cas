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

theorem localBalance (p_A p_A_t p_A_t_t p_A_t_x p_A_x p_A_x_x p_B p_B_t p_B_t_t p_B_t_x p_B_x p_B_x_x p_u p_u_t p_u_t_t p_u_t_x p_u_x p_u_x_x : ℝ) :
    (plus (plus (plus (plus (plus (product (probe (1/2) 0) (raised (probe p_A_t p_A_t_t) 2)) (product (probe (3/5) 0) (raised (probe p_u_x p_u_t_x) 2))) (product (probe (8/25) 0) (raised (probe p_A_x p_A_t_x) 2))) (product (probe (9/8) 0) (raised (probe p_B_t p_B_t_t) 2))) (product (probe (15/16) 0) (raised (probe p_u_t p_u_t_t) 2))) (product (probe (18/25) 0) (raised (probe p_B_x p_B_t_x) 2))).rate 0 + (plus (plus (product (product (probe (-36/25) 0) (probe p_B_t p_B_t_x)) (probe p_B_x p_B_x_x)) (product (product (probe (-16/25) 0) (probe p_A_t p_A_t_x)) (probe p_A_x p_A_x_x))) (product (product (probe (-6/5) 0) (probe p_u_t p_u_t_x)) (probe p_u_x p_u_x_x))).rate 0 = ((-1 : ℝ) * p_u_t) * (((-15/8 : ℝ) * p_u_t_t) + ((6/5 : ℝ) * p_u_x_x)) + ((-1 : ℝ) * p_A_t) * (((-1 : ℝ) * p_A_t_t) + ((16/25 : ℝ) * p_A_x_x)) + ((-1 : ℝ) * p_B_t) * (((-9/4 : ℝ) * p_B_t_t) + ((36/25 : ℝ) * p_B_x_x)) ∧
    (plus (plus (product (probe p_A_t p_A_t_t) (probe p_A_x p_A_t_x)) (product (product (probe (9/4) 0) (probe p_B_t p_B_t_t)) (probe p_B_x p_B_t_x))) (product (product (probe (15/8) 0) (probe p_u_t p_u_t_t)) (probe p_u_x p_u_t_x))).rate 0 + (plus (plus (plus (plus (plus (product (probe (-18/25) 0) (raised (probe p_B_x p_B_x_x) 2)) (product (probe (-15/16) 0) (raised (probe p_u_t p_u_t_x) 2))) (product (probe (-9/8) 0) (raised (probe p_B_t p_B_t_x) 2))) (product (probe (-8/25) 0) (raised (probe p_A_x p_A_x_x) 2))) (product (probe (-3/5) 0) (raised (probe p_u_x p_u_x_x) 2))) (product (probe (-1/2) 0) (raised (probe p_A_t p_A_t_x) 2))).rate 0 = ((-1 : ℝ) * p_u_x) * (((-15/8 : ℝ) * p_u_t_t) + ((6/5 : ℝ) * p_u_x_x)) + ((-1 : ℝ) * p_A_x) * (((-1 : ℝ) * p_A_t_t) + ((16/25 : ℝ) * p_A_x_x)) + ((-1 : ℝ) * p_B_x) * (((-9/4 : ℝ) * p_B_t_t) + ((36/25 : ℝ) * p_B_x_x)) ∧
    (product (probe (-25) 0) (probe p_u_t p_u_t_t)).rate 0 + (product (probe (16) 0) (probe p_u_x p_u_x_x)).rate 0 = (40/3 : ℝ) * (((-15/8 : ℝ) * p_u_t_t) + ((6/5 : ℝ) * p_u_x_x)) ∧
    (product (probe (-25) 0) (probe p_A_t p_A_t_t)).rate 0 + (product (probe (16) 0) (probe p_A_x p_A_x_x)).rate 0 = (25 : ℝ) * (((-1 : ℝ) * p_A_t_t) + ((16/25 : ℝ) * p_A_x_x)) ∧
    (product (probe (-25) 0) (probe p_B_t p_B_t_t)).rate 0 + (product (probe (16) 0) (probe p_B_x p_B_x_x)).rate 0 = (100/9 : ℝ) * (((-9/4 : ℝ) * p_B_t_t) + ((36/25 : ℝ) * p_B_x_x)) ∧
    (plus (product (product (probe (-25) 0) (probe p_A p_A_t)) (probe p_u_t p_u_t_t)) (product (product (probe (25) 0) (probe p_A_t p_A_t_t)) (probe p_u p_u_t))).rate 0 + (plus (product (product (probe (-16) 0) (probe p_A_x p_A_x_x)) (probe p_u p_u_x)) (product (product (probe (16) 0) (probe p_A p_A_x)) (probe p_u_x p_u_x_x))).rate 0 = ((40/3 : ℝ) * p_A) * (((-15/8 : ℝ) * p_u_t_t) + ((6/5 : ℝ) * p_u_x_x)) + ((-25 : ℝ) * p_u) * (((-1 : ℝ) * p_A_t_t) + ((16/25 : ℝ) * p_A_x_x)) ∧
    (plus (product (product (probe (-25) 0) (probe p_B p_B_t)) (probe p_u_t p_u_t_t)) (product (product (probe (25) 0) (probe p_B_t p_B_t_t)) (probe p_u p_u_t))).rate 0 + (plus (product (product (probe (-16) 0) (probe p_B_x p_B_x_x)) (probe p_u p_u_x)) (product (product (probe (16) 0) (probe p_B p_B_x)) (probe p_u_x p_u_x_x))).rate 0 = ((40/3 : ℝ) * p_B) * (((-15/8 : ℝ) * p_u_t_t) + ((6/5 : ℝ) * p_u_x_x)) + ((-100/9 : ℝ) * p_u) * (((-9/4 : ℝ) * p_B_t_t) + ((36/25 : ℝ) * p_B_x_x)) ∧
    (plus (product (product (probe (-25) 0) (probe p_A_t p_A_t_t)) (probe p_B p_B_t)) (product (product (probe (25) 0) (probe p_A p_A_t)) (probe p_B_t p_B_t_t))).rate 0 + (plus (product (product (probe (-16) 0) (probe p_A p_A_x)) (probe p_B_x p_B_x_x)) (product (product (probe (16) 0) (probe p_A_x p_A_x_x)) (probe p_B p_B_x))).rate 0 = ((25 : ℝ) * p_B) * (((-1 : ℝ) * p_A_t_t) + ((16/25 : ℝ) * p_A_x_x)) + ((-100/9 : ℝ) * p_A) * (((-9/4 : ℝ) * p_B_t_t) + ((36/25 : ℝ) * p_B_x_x)) ∧
    (plus (product (probe (16) 0) (raised (probe p_u_x p_u_t_x) 2)) (product (probe (25) 0) (raised (probe p_u_t p_u_t_t) 2))).rate 0 + (product (product (probe (-32) 0) (probe p_u_t p_u_t_x)) (probe p_u_x p_u_x_x)).rate 0 = ((-80/3 : ℝ) * p_u_t) * (((-15/8 : ℝ) * p_u_t_t) + ((6/5 : ℝ) * p_u_x_x)) ∧
    (product (product (probe (-50) 0) (probe p_u_t p_u_t_t)) (probe p_u_x p_u_t_x)).rate 0 + (plus (product (probe (16) 0) (raised (probe p_u_x p_u_x_x) 2)) (product (probe (25) 0) (raised (probe p_u_t p_u_t_x) 2))).rate 0 = ((80/3 : ℝ) * p_u_x) * (((-15/8 : ℝ) * p_u_t_t) + ((6/5 : ℝ) * p_u_x_x)) ∧
    (plus (product (product (probe (16) 0) (probe p_A_x p_A_t_x)) (probe p_u_x p_u_t_x)) (product (product (probe (25) 0) (probe p_A_t p_A_t_t)) (probe p_u_t p_u_t_t))).rate 0 + (plus (product (product (probe (-16) 0) (probe p_A_t p_A_t_x)) (probe p_u_x p_u_x_x)) (product (product (probe (-16) 0) (probe p_A_x p_A_x_x)) (probe p_u_t p_u_t_x))).rate 0 = ((-40/3 : ℝ) * p_A_t) * (((-15/8 : ℝ) * p_u_t_t) + ((6/5 : ℝ) * p_u_x_x)) + ((-25 : ℝ) * p_u_t) * (((-1 : ℝ) * p_A_t_t) + ((16/25 : ℝ) * p_A_x_x)) ∧
    (plus (product (product (probe (-25) 0) (probe p_A_t p_A_t_t)) (probe p_u_x p_u_t_x)) (product (product (probe (-25) 0) (probe p_A_x p_A_t_x)) (probe p_u_t p_u_t_t))).rate 0 + (plus (product (product (probe (16) 0) (probe p_A_x p_A_x_x)) (probe p_u_x p_u_x_x)) (product (product (probe (25) 0) (probe p_A_t p_A_t_x)) (probe p_u_t p_u_t_x))).rate 0 = ((40/3 : ℝ) * p_A_x) * (((-15/8 : ℝ) * p_u_t_t) + ((6/5 : ℝ) * p_u_x_x)) + ((25 : ℝ) * p_u_x) * (((-1 : ℝ) * p_A_t_t) + ((16/25 : ℝ) * p_A_x_x)) ∧
    (plus (product (product (probe (16) 0) (probe p_B_x p_B_t_x)) (probe p_u_x p_u_t_x)) (product (product (probe (25) 0) (probe p_B_t p_B_t_t)) (probe p_u_t p_u_t_t))).rate 0 + (plus (product (product (probe (-16) 0) (probe p_B_t p_B_t_x)) (probe p_u_x p_u_x_x)) (product (product (probe (-16) 0) (probe p_B_x p_B_x_x)) (probe p_u_t p_u_t_x))).rate 0 = ((-40/3 : ℝ) * p_B_t) * (((-15/8 : ℝ) * p_u_t_t) + ((6/5 : ℝ) * p_u_x_x)) + ((-100/9 : ℝ) * p_u_t) * (((-9/4 : ℝ) * p_B_t_t) + ((36/25 : ℝ) * p_B_x_x)) ∧
    (plus (product (product (probe (-25) 0) (probe p_B_t p_B_t_t)) (probe p_u_x p_u_t_x)) (product (product (probe (-25) 0) (probe p_B_x p_B_t_x)) (probe p_u_t p_u_t_t))).rate 0 + (plus (product (product (probe (16) 0) (probe p_B_x p_B_x_x)) (probe p_u_x p_u_x_x)) (product (product (probe (25) 0) (probe p_B_t p_B_t_x)) (probe p_u_t p_u_t_x))).rate 0 = ((40/3 : ℝ) * p_B_x) * (((-15/8 : ℝ) * p_u_t_t) + ((6/5 : ℝ) * p_u_x_x)) + ((100/9 : ℝ) * p_u_x) * (((-9/4 : ℝ) * p_B_t_t) + ((36/25 : ℝ) * p_B_x_x)) ∧
    (plus (product (probe (16) 0) (raised (probe p_A_x p_A_t_x) 2)) (product (probe (25) 0) (raised (probe p_A_t p_A_t_t) 2))).rate 0 + (product (product (probe (-32) 0) (probe p_A_t p_A_t_x)) (probe p_A_x p_A_x_x)).rate 0 = ((-50 : ℝ) * p_A_t) * (((-1 : ℝ) * p_A_t_t) + ((16/25 : ℝ) * p_A_x_x)) ∧
    (product (product (probe (-50) 0) (probe p_A_t p_A_t_t)) (probe p_A_x p_A_t_x)).rate 0 + (plus (product (probe (16) 0) (raised (probe p_A_x p_A_x_x) 2)) (product (probe (25) 0) (raised (probe p_A_t p_A_t_x) 2))).rate 0 = ((50 : ℝ) * p_A_x) * (((-1 : ℝ) * p_A_t_t) + ((16/25 : ℝ) * p_A_x_x)) ∧
    (plus (product (product (probe (16) 0) (probe p_A_x p_A_t_x)) (probe p_B_x p_B_t_x)) (product (product (probe (25) 0) (probe p_A_t p_A_t_t)) (probe p_B_t p_B_t_t))).rate 0 + (plus (product (product (probe (-16) 0) (probe p_A_t p_A_t_x)) (probe p_B_x p_B_x_x)) (product (product (probe (-16) 0) (probe p_A_x p_A_x_x)) (probe p_B_t p_B_t_x))).rate 0 = ((-25 : ℝ) * p_B_t) * (((-1 : ℝ) * p_A_t_t) + ((16/25 : ℝ) * p_A_x_x)) + ((-100/9 : ℝ) * p_A_t) * (((-9/4 : ℝ) * p_B_t_t) + ((36/25 : ℝ) * p_B_x_x)) ∧
    (plus (product (product (probe (-25) 0) (probe p_A_t p_A_t_t)) (probe p_B_x p_B_t_x)) (product (product (probe (-25) 0) (probe p_A_x p_A_t_x)) (probe p_B_t p_B_t_t))).rate 0 + (plus (product (product (probe (16) 0) (probe p_A_x p_A_x_x)) (probe p_B_x p_B_x_x)) (product (product (probe (25) 0) (probe p_A_t p_A_t_x)) (probe p_B_t p_B_t_x))).rate 0 = ((25 : ℝ) * p_B_x) * (((-1 : ℝ) * p_A_t_t) + ((16/25 : ℝ) * p_A_x_x)) + ((100/9 : ℝ) * p_A_x) * (((-9/4 : ℝ) * p_B_t_t) + ((36/25 : ℝ) * p_B_x_x)) ∧
    (plus (product (probe (16) 0) (raised (probe p_B_x p_B_t_x) 2)) (product (probe (25) 0) (raised (probe p_B_t p_B_t_t) 2))).rate 0 + (product (product (probe (-32) 0) (probe p_B_t p_B_t_x)) (probe p_B_x p_B_x_x)).rate 0 = ((-200/9 : ℝ) * p_B_t) * (((-9/4 : ℝ) * p_B_t_t) + ((36/25 : ℝ) * p_B_x_x)) ∧
    (product (product (probe (-50) 0) (probe p_B_t p_B_t_t)) (probe p_B_x p_B_t_x)).rate 0 + (plus (product (probe (16) 0) (raised (probe p_B_x p_B_x_x) 2)) (product (probe (25) 0) (raised (probe p_B_t p_B_t_x) 2))).rate 0 = ((200/9 : ℝ) * p_B_x) * (((-9/4 : ℝ) * p_B_t_t) + ((36/25 : ℝ) * p_B_x_x)) := by
  constructor
  · check_divergence
  constructor
  · check_divergence
  constructor
  · check_divergence
  constructor
  · check_divergence
  constructor
  · check_divergence
  constructor
  · check_divergence
  constructor
  · check_divergence
  constructor
  · check_divergence
  constructor
  · check_divergence
  constructor
  · check_divergence
  constructor
  · check_divergence
  constructor
  · check_divergence
  constructor
  · check_divergence
  constructor
  · check_divergence
  constructor
  · check_divergence
  constructor
  · check_divergence
  constructor
  · check_divergence
  constructor
  · check_divergence
  constructor
  · check_divergence
  check_divergence

end Generated

#print axioms Generated.localBalance
