module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Real scalar certificate for the best fit to an axial plus null tensor.
No division by the transverse components, which can vanish independently. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
@[expose] public section
noncomputable section
namespace CopyBound.Nearest
open Set

/-- The transverse optimum occurs at the unique zero of this polynomial. -/
def tilt (D N r : ℝ) := 3*D*(r^4-1) + 2*N*r*(1+3*r^2)

def width (r : ℝ) := 3+2*r^2+3*r^4
def amplitude (D N r : ℝ) := 12*(D*r+N)/width r
def score (D N r : ℝ) := 12*(D*r+N)^2/width r
def best (D N r : ℝ) := max (6*D^2) (score D N r)
def errorSq (D N r : ℝ) := 6*D^2 + 4*N^2 - best D N r

def span (p q : ℝ) := 3*p^4 + 2*p^2*q^2 + 3*q^4
def edge (p q : ℝ) := p^2 + q^2 - 2*p*q/3
def lower (x p q : ℝ) := (x+(p^2+q^2)/2)^2 - (x+p*q)^2/3

theorem wide (r : ℝ) : 0<width r := by unfold width; positivity

variable {D N r t : ℝ}

theorem tilt_strict (d : 0<D) (n : 0≤N) : StrictMonoOn (tilt D N) (Ici 0) := by
  intro r h t _ lt
  have x : 0≤r := h
  have main := mul_lt_mul_of_pos_left (pow_lt_pow_left₀ lt x (by decide : 4≠0))
    (by positivity : 0<3*D)
  have linear := mul_le_mul_of_nonneg_left lt.le n
  have cubic := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ x lt.le 3) n
  unfold tilt
  linarith only [main,linear,cubic]

theorem optimum (d : 0<D) (n : 0<N) :
    ∃! r, r∈Ioo (0:ℝ) 1 ∧ tilt D N r=0 := by
  have lo : tilt D N 0<0 := by unfold tilt; linarith
  have hi : 0<tilt D N 1 := by unfold tilt; linarith
  have con : Continuous (tilt D N) := by unfold tilt; fun_prop
  obtain ⟨r,hr,e⟩ := intermediate_value_Icc zero_le_one con.continuousOn ⟨lo.le,hi.le⟩
  have pos : 0<r := hr.1.lt_of_ne (fun a => lo.ne (a ▸ e))
  have small : r<1 := hr.2.lt_of_ne (fun a => hi.ne' (a ▸ e))
  exact ⟨r,⟨⟨pos,small⟩,e⟩,fun t ht =>
    (tilt_strict d n.le).injOn ht.1.1.le pos.le (ht.2.trans e.symm)⟩

theorem score_eq (D N r : ℝ) :
    score D N r * width r = 12*(D*r+N)^2 :=
  div_mul_cancel₀ _ (wide r).ne'

theorem tangent (h : tilt D N r=0) :
    score D N r*r*(1+3*r^2) = 6*D*(D*r+N) := by
  unfold score
  have hn := (wide r).ne'
  field_simp
  unfold width
  unfold tilt at h
  linear_combination 6*(D*r+N)*h

theorem factor (h : tilt D N r=0) (p q : ℝ) :
    score D N r*span p q - 12*(D*p*q+N*p^2)^2 =
      (q-r*p)^2*(3*score D N r*(q+r*p)^2 + ((2+6*r^2)*score D N r-12*D^2)*p^2) := by
  have line := tangent h
  have val := score_eq D N r
  unfold width at val
  unfold span
  linear_combination p^4*val + 4*p^3*(q-r*p)*line

theorem transverse (d : 0≤D) (n : 0≤N) (pos : 0<r) (h : tilt D N r=0)
    (p q : ℝ) : 12*(D*p*q+N*p^2)^2 ≤ score D N r * span p q := by
  have s : 0≤score D N r := div_nonneg (by positivity) (wide r).le
  have a : 0≤(2+6*r^2)*score D N r-12*D^2 := by
    apply nonneg_of_mul_nonneg_right _ pos
    nlinarith only [tangent h,mul_nonneg d n]
  rw [←sub_nonneg,factor h]
  positivity

theorem edge_pos (p q : ℝ) : 0≤edge p q := by
  unfold edge
  nlinarith only [sq_nonneg (p-q),sq_nonneg p,sq_nonneg q]

theorem mixed {U D C : ℝ} (p q : ℝ) (u : 0≤U) (b : 6*D^2≤U)
    (c : 12*C^2≤U*span p q) : 4*D*C ≤ U*edge p q := by
  have gap : 0 ≤ (U*edge p q)^2-(4*D*C)^2 := by
    rw [show (U*edge p q)^2-(4*D*C)^2 =
      U^2*(p-q)^4/3 + 2/9*U*(U*span p q-12*C^2) + 8/3*C^2*(U-6*D^2) by
        unfold edge span; ring]
    have f := sub_nonneg.mpr b
    have g := sub_nonneg.mpr c
    positivity
  have a := mul_nonneg u (edge_pos p q)
  nlinarith only [a,gap]

theorem combined (d : 0<D) (n : 0≤N) (pos : 0<r) (h : tilt D N r=0)
    (x p q : ℝ) (hx : 0≤x) :
    (D*(2*x+p*q)+N*p^2)^2 ≤ best D N r * lower x p q := by
  let U := best D N r
  have b : 6*D^2≤U := le_max_left _ _
  have u : 0≤U := le_trans (by positivity) b
  have l : score D N r ≤ U := le_max_right _ _
  have c := (transverse d.le n pos h p q).trans
    (mul_le_mul_of_nonneg_right l (by unfold span; positivity))
  have m := mul_le_mul_of_nonneg_right (mixed p q u b c) hx
  have k := mul_le_mul_of_nonneg_right b (sq_nonneg x)
  change _ ≤ U * _
  unfold edge at m
  unfold span at c
  unfold lower
  linarith only [m,k,c]

theorem savings {A H L U : ℝ} (hu : 0<U) (fit : H^2 ≤ U*L) :
    2*A*H - A^2*L ≤ U := by
  apply le_of_mul_le_mul_left _ hu
  nlinarith only [sq_nonneg (U-A*H),mul_le_mul_of_nonneg_left fit (sq_nonneg A)]

end CopyBound.Nearest
