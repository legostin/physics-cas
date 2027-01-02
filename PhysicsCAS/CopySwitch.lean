module

public import PhysicsCAS.CopyAttain

/-! A rationally testable transition between the two best fits. The
transverse error decreases after the switch even as the null term grows. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
@[expose] public section
noncomputable section
namespace CopyBound.Nearest
open Set

def crossing (t : ℝ) := 6*t^6 + 3*t^4 - 1
def critical (t : ℝ) := 3*t^3
def shape (x : ℝ) := 9*x*(x^2+6*x+1)/(1+3*x)^2
def gap (D N : ℝ) := 27*D*(D-N)^2-8*N^3

variable {D N r t x y : ℝ}

theorem crossing_strict : StrictMonoOn crossing (Ici 0) := by
  intro x hx y _ lt
  have p : 0≤x := hx
  unfold crossing
  linarith only [pow_lt_pow_left₀ lt p (by decide : 6≠0),pow_lt_pow_left₀ lt p (by decide : 4≠0)]

theorem transition : ∃! t, t∈Ioo (0:ℝ) 1 ∧ crossing t=0 := by
  have lo : crossing 0 < 0 := by norm_num [crossing]
  have hi : 0 < crossing 1 := by norm_num [crossing]
  have con : Continuous crossing := by unfold crossing; fun_prop
  obtain ⟨r,hr,e⟩ := intermediate_value_Icc zero_le_one con.continuousOn ⟨lo.le,hi.le⟩
  have pos : 0<r := hr.1.lt_of_ne (fun a => lo.ne (a ▸ e))
  have small : r<1 := hr.2.lt_of_ne (fun a => hi.ne' (a ▸ e))
  exact ⟨r,⟨⟨pos,small⟩,e⟩,fun t ht =>
    crossing_strict.injOn ht.1.1.le pos.le (ht.2.trans e.symm)⟩

theorem shape_strict : StrictMonoOn shape (Ici 0) := by
  intro x hx y hy lt
  have a : 0≤x := hx
  have b : 0≤y := hy
  unfold shape
  rw [div_lt_div_iff₀ (by positivity) (by positivity),←sub_pos]
  convert (show 0<9*(y-x)*
    (9*x^2*y^2+6*x^2*y+x^2+6*x*y^2+28*x*y+6*x+y^2+6*y+1) by
      have := sub_pos.mpr lt; positivity) using 1
  ring

theorem identity (h : tilt D N r=0) :
    (score D N r-6*D^2)*r^2*(1+3*r^2)^2 = -9*D^2*crossing r := by
  have g := tangent h
  unfold tilt at h
  unfold crossing
  linear_combination r*(1+3*r^2)*g + 3*D*h

theorem transverse_error (pos : 0<r) (h : tilt D N r=0) :
    6*D^2+4*N^2-score D N r = D^2*shape (r^2) := by
  have id := identity h
  unfold crossing at id
  unfold tilt at h
  rw [shape,←mul_div_assoc,eq_div_iff (by positivity)]
  apply mul_left_cancel₀ (show r^2≠0 by positivity)
  linear_combination (2*N*r*(1+3*r^2)+3*D*(1-r^4))*h - id

theorem minimum (pos : 0<r) (h : tilt D N r=0) :
    errorSq D N r = min (4*N^2) (D^2*shape (r^2)) := by
  rw [errorSq,best,←transverse_error pos h]
  rcases le_total (score D N r) (6*D^2) with k|k
  · rw [max_eq_left k,min_eq_left (by linarith)]
    ring
  rw [max_eq_right k,min_eq_right (by linarith)]

theorem threshold (e : crossing t=0) (D N : ℝ) :
    tilt D N t = 2*t*(1+3*t^2)*(N-critical t*D) := by
  unfold crossing at e
  unfold tilt critical
  linear_combination 3*D*e

theorem ratio (d : 0<D) (n : 0<N) (ht : 0<t) (e : crossing t=0)
    (pos : 0<r) (h : tilt D N r=0) :
    t≤r ↔ N≤critical t*D := by
  rw [←(tilt_strict d n.le).le_iff_le ht.le pos.le,threshold e,h]
  have c : 0<2*t*(1+3*t^2) := by positivity
  constructor
  · intro l
    exact le_of_not_gt fun q => (mul_pos c (sub_pos.mpr q)).not_ge l
  exact fun l => mul_nonpos_of_nonneg_of_nonpos c.le (sub_nonpos.mpr l)

theorem axial (d : 0<D) (n : 0<N) (ht : 0<t) (e : crossing t=0)
    (pos : 0<r) (h : tilt D N r=0) :
    score D N r ≤ 6*D^2 ↔ N≤critical t*D := by
  rw [←ratio d n ht e pos h,←crossing_strict.le_iff_le ht.le pos.le,e,←sub_nonpos]
  have c : 0<r^2*(1+3*r^2)^2 := by positivity
  have g : -9*D^2 < 0 := by nlinarith
  rw [←mul_le_mul_iff_left₀ c,zero_mul,←mul_assoc,identity h]
  constructor
  · intro l
    exact le_of_not_gt fun q => (mul_pos_of_neg_of_neg g q).not_ge l
  exact fun l => mul_nonpos_of_nonpos_of_nonneg g.le l

theorem gap_decreasing (d : 0<D) : StrictAnti (gap D) := by
  intro x y lt
  unfold gap
  rw [←sub_pos]
  have v : 0 < 54*D^2-27*D*(x+y)+8*(x^2+x*y+y^2) := by
    nlinarith only [sq_nonneg (4*(x+y)-9*D),sq_nonneg (x-y),sq_pos_of_pos d]
  convert mul_pos (sub_pos.mpr lt) v using 1
  ring

theorem critical_gap (e : crossing t=0) (D : ℝ) :
    gap (D^2) ((critical t*D)^2) = 0 := by
  unfold gap critical
  unfold crossing at e
  linear_combination -27*D^6*(36*t^12-18*t^10+9*t^8-12*t^6+3*t^4+1)*e

theorem criterion (d : 0<D) (n : 0<N) (pos : 0<r) (h : tilt D N r=0) :
    score D N r ≤ 6*D^2 ↔ 0 ≤ gap (D^2) (N^2) := by
  obtain ⟨t,⟨⟨ht,_⟩,e⟩,_⟩ := transition
  have l : 0≤critical t*D := by unfold critical; positivity
  rw [axial d n ht e pos h,←critical_gap e D,
      (gap_decreasing (sq_pos_of_pos d)).le_iff_ge,
      sq_le_sq₀ n.le l]

end CopyBound.Nearest
