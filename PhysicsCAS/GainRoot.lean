module

public import PhysicsCAS.HalfTrace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option maxHeartbeats 2800000
@[expose] public section
noncomputable section
namespace CopyBound.Gain
open Matrix Finset Nearest Half
open scoped ComplexConjugate

/-! Choose a short signed root of a quadratic. -/

def eqn (s r y q : ℝ) := (1-3*r^2*s^2)*q^2+6*r*s*q+4*y^2*(1-3*r^2)-3

variable {s r y z : ℝ}

theorem end_sign (hs : 0≤s) (ls : s≤1) (w : 0≤1-3*r^2)
    (f : (3+s^2)*y=3*s) (cap : (3+s^2)*z^2=9) (dir : 0≤r*z) :
    0≤eqn s r y z := by
  have a : s^2≤1 := by nlinarith
  have b : z^2≤3 := by nlinarith [sq_nonneg (s*z)]
  have c : 0≤r*s*z := by simpa [mul_right_comm] using mul_nonneg dir hs
  have d : (r*s*z)^2 ≤ 1 := by
    rw [mul_pow,mul_pow]
    have h := mul_le_mul (show r^2≤1/3 by linarith) a (sq_nonneg s) (by norm_num)
    linarith only [mul_le_mul h b (sq_nonneg z) (by norm_num)]
  have e : 0≤4*y^2-s^2*z^2 := by
    apply nonneg_of_mul_nonneg_right _ (show 0<(3+s^2)^2 by positivity)
    have h : (3+s^2)^2*y^2=9*s^2 := by rw [←mul_pow,f,mul_pow];norm_num
    have u := congrArg (fun x : ℝ => (3+s^2)*s^2*x) cap
    linear_combination -4*h + u + 9*s^2*a
  unfold eqn
  have v : r^2*s^2*z^2≤r*s*z := by nlinarith [sq_nonneg (r*s*z-1)]
  linarith only [cap,mul_nonneg e w,v,sq_nonneg (s*z)]

theorem short_root (hs : 0≤s) (ls : s≤1) (w : 0≤1-3*r^2)
    (f : (3+s^2)*y=3*s) :
    ∃ q : ℝ, 0≤r*q ∧ (3+s^2)*q^2≤9 ∧ eqn s r y q=0 := by
  have m : 0 < 3+s^2 := by positivity
  have b : ∃ z, (3+s^2)*z^2=9 ∧ 0≤r*z := by
    let v := Real.sqrt (9/(3+s^2))
    have a : (3+s^2)*v^2=9 := by
      rw [Real.sq_sqrt (by positivity)]
      field_simp
    by_cases d : 0≤r*v
    · exact ⟨v,a,d⟩
    exact ⟨-v,by rw [neg_sq,a],by rw [mul_neg]; linarith⟩
  obtain ⟨z,cap,dir⟩ := b
  have u : 0≤y := nonneg_of_mul_nonneg_right (by rw [f]; positivity) m
  have v : y≤3/4 := by
    apply le_of_mul_le_mul_left _ m
    rw [f]
    nlinarith [mul_nonneg (sub_nonneg.mpr ls) (show 0≤3-s by linarith)]
  have lo : eqn s r y 0 ≤ 0 := by
    unfold eqn
    nlinarith [sq_nonneg (r*y)]
  have cont : ContinuousOn (fun t : ℝ => eqn s r y (t*z)) (Set.Icc 0 1) := by
    unfold eqn
    fun_prop
  obtain ⟨t,⟨p,l⟩,e⟩ := intermediate_value_Icc (show (0:ℝ)≤1 by norm_num)
    cont (show (0:ℝ)∈Set.Icc (eqn s r y (0*z)) (eqn s r y (1*z)) from
      ⟨by rwa [zero_mul],by rw [one_mul]; exact end_sign hs ls w f cap dir⟩)
  refine ⟨t*z,by rw [mul_left_comm];exact mul_nonneg p dir,?_,e⟩
  rw [mul_pow,mul_left_comm,cap]
  nlinarith


end CopyBound.Gain
