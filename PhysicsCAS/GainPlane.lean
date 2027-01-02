module

public import PhysicsCAS.GainRoot
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option maxHeartbeats 2800000
@[expose] public section
noncomputable section
namespace CopyBound.Gain
open Matrix Finset Nearest Half
open scoped ComplexConjugate

/-! Build a unit direction in a coordinate plane with a guaranteed gain. -/

def merit (s r L p t : ℝ) : ℝ :=
  -3 - (1+3*(1-3*r^2))*s^2 + 6*(1-3*r^2)*s*L +
  12*r*s*p + 8*s*t + s^2*L^2 + (-3*r*L+2*p)^2

def cut (s r : ℝ) := 3*(1-3*r^2)*(1-s^2)/4
def pole (s r q : ℝ) := s+r*(1-s^2)*q
def side (s r q : ℝ) := -(1-3*r^2)*(1-s^2)*q/2
def lift (s r y : ℝ) := y*(1-3*r^2)*(1-s^2)

variable {s r q y a : ℝ}

theorem circle (e : eqn s r y q=0) :
    1-pole s r q^2 = (1-3*r^2)*(1-s^2)*(q^2+4*y^2)/3 := by
  unfold eqn at e
  unfold pole
  linear_combination -(1-s^2)*e/3

theorem disk (e : eqn s r y q=0) :
    cut s r * (1-pole s r q^2) = side s r q^2 + lift s r y^2 := by
  rw [circle e]
  unfold cut side lift
  ring

theorem lower_formula (e : eqn s r y q=0) (f : (3+s^2)*y=3*s) :
    (3+s^2)*merit s r (pole s r q) (side s r q) (lift s r y) =
    4/3*(1-3*r^2)*s^2*(1-s^2)*(9-(3+s^2)*q^2) := by
  unfold eqn at e
  unfold merit pole side lift
  linear_combination
    (1-s^2)*(3+s^2)^2*e/3 + (1-3*r^2)*(1-s^2)*
    (8*s-4/3*((3+s^2)*y+3*s))*f

theorem direction (a : ℝ) (hs : 0≤s) (ls : s≤1) (w : 0≤1-3*r^2)
    (ha : cut s r < a^2) :
    ∃ L X Y : ℝ, 0≤L ∧ L^2+X^2+Y^2=1 ∧ 0≤merit s r L (a*X) (a*Y) := by
  have d : 0<3+s^2 := by positivity
  let y := 3*s/(3+s^2)
  have f : (3+s^2)*y=3*s := by unfold y;field_simp
  obtain ⟨q,u,b,e⟩ := short_root hs ls w f
  have l : 0≤1-s^2 := by nlinarith
  have n : 0≤pole s r q := by
    unfold pole
    rw [mul_right_comm]
    exact add_nonneg hs (mul_nonneg u l)
  have h : 0≤1-pole s r q^2 := by rw [circle e];positivity
  have m : 0≤merit s r (pole s r q) (side s r q) (lift s r y) := by
    apply nonneg_of_mul_nonneg_right _ d
    rw [lower_formula e f]
    have := sub_nonneg.mpr b
    positivity
  have j : lift s r y^2≤a^2*(1-pole s r q^2)-side s r q^2 := by
    linarith only [mul_le_mul_of_nonneg_right ha.le h,disk e]
  let t := Real.sqrt (a^2*(1-pole s r q^2)-side s r q^2)
  have z : t^2=a^2*(1-pole s r q^2)-side s r q^2 :=
    Real.sq_sqrt ((sq_nonneg _).trans j)
  have v : lift s r y ≤ t := by nlinarith [show 0≤t by positivity]
  have nz : a≠0 := by
    have p : 0≤cut s r := by unfold cut;positivity
    exact left_ne_zero_of_mul (show a*a≠0 by nlinarith)
  refine ⟨pole s r q, side s r q/a, t/a,n,?_,?_⟩
  · field_simp
    linear_combination z
  rw [mul_div_cancel₀ _ nz,mul_div_cancel₀ _ nz]
  unfold merit at m ⊢
  linarith only [m,mul_le_mul_of_nonneg_left v hs]


end CopyBound.Gain
