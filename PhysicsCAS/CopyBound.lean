module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A sharp lower bound for each constituent of a squared complex invariant.
The hypotheses only need the Gram inequality. No field equation is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public section
noncomputable section
namespace CopyBound

/-- Squared relative radius at the contact parameter r, 0 ≤ r ≤ 1. -/
def budget (r : ℝ) := (1+r^2)*(1-r^2)^2

/-- Minimum of the two squared field norms in units of the square root
of the target magnitude. -/
def floorAt (r : ℝ) := r*(1+r^2)/4

/-- The invariant is (u-v)+2ic for squared norms u, v and dot product c. -/
def field (u v c : ℝ) : ℂ := ⟨u-v,2*c⟩

structure Gram (u v c : ℝ) : Prop where
  left : 0≤u
  right : 0≤v
  cs : c^2≤u*v

/-- The squared residual at a target −s² on the real axis. -/
def loss (s x y : ℝ) := (s^2+x^2-y^2)^2+(2*x*y)^2

theorem loss_eq (s x y : ℝ) :
    loss s x y = (s^2-(x^2+y^2))^2+4*s^2*x^2 := by
  unfold loss
  ring

theorem envelope (s r q : ℝ) :
    (s^2-q^2)^2+4*s^2*(q-2*floorAt r*s)^2-budget r*s^4 =
      (q-r*s)^2*((q+r*s)^2+2*(r*s)^2+2*s^2) := by
  unfold floorAt budget
  ring

private theorem support (s r q : ℝ) :
    budget r*s^4 ≤ (s^2-q^2)^2+4*s^2*(q-2*floorAt r*s)^2 := by
  rw [←sub_nonneg,envelope]
  positivity

variable {s x y r u v c : ℝ}

theorem floor_bounds (hr : 0≤r) (one : r≤1) :
    0≤floorAt r ∧ 2*floorAt r ≤ 1 := by
  unfold floorAt
  refine ⟨by positivity,?_⟩
  have sq : r^2≤1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left sq hr]

theorem limit (hs : 0<s) (hr : 0≤r) (one : r≤1)
    (h : loss s x y ≤ budget r*s^4) :
    |x| + 2*floorAt r*s ≤ Real.sqrt (x^2+y^2) := by
  let q := Real.sqrt (x^2+y^2)
  have hn : 0≤q := Real.sqrt_nonneg _
  have hq : q^2=x^2+y^2 := Real.sq_sqrt (by positivity)
  rw [loss_eq,←hq] at h
  have br := floor_bounds hr one
  let k := 2*floorAt r*s
  have upper : k≤s := mul_le_of_le_one_left hs.le br.2
  have lower : k≤q := by
    by_contra! bad
    have lt : q^2<k^2 := by nlinarith
    have le : k^2≤s^2 := by nlinarith
    have lt' : (s^2-k^2)^2 < (s^2-q^2)^2 := by
      exact sq_lt_sq' (by linarith) (by linarith)
    have f := support s r k
    change budget r*s^4≤(s^2-k^2)^2+4*s^2*(k-k)^2 at f
    rw [sub_self,zero_pow (by decide),mul_zero,add_zero] at f
    exact lt'.not_ge ((le_add_of_nonneg_right (by positivity)).trans (h.trans f))
  change |x|+k≤q
  rw [←le_sub_iff_add_le]
  by_contra! bad
  have lt : (q-k)^2<x^2 := by
    rw [←sq_abs x]
    exact sq_lt_sq' (by linarith) bad
  have f := support s r q
  exact (add_lt_add_right (mul_lt_mul_of_pos_left lt (by positivity : 0<4*s^2))
    ((s^2-q^2)^2)).not_ge (h.trans f)

theorem both (g : Gram u v c) (hs : 0<s) (hr : 0≤r) (one : r≤1)
    (h : loss s (u-v) (2*c) ≤ budget r*s^4) :
    floorAt r*s ≤ u ∧ floorAt r*s ≤ v := by
  have upper : Real.sqrt ((u-v)^2+(2*c)^2) ≤ u+v := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨add_nonneg g.left g.right, by nlinarith [g.cs]⟩
  have l := (limit hs hr one h).trans upper
  constructor <;> linarith only [l,le_abs_self (u-v),neg_le_abs (u-v)]

end CopyBound
