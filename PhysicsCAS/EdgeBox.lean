module

public import PhysicsCAS.EdgeResponse

/-! Bounds scale as e² uniformly down to zero. They leave a strict margin at n = 2 as well as n = 3. -/
@[expose] public section
noncomputable section
namespace Beam
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 2300000

open Pulse
namespace Edge

variable {n e a : ℝ}

theorem amplitude (h : 2≤n) (t : ℝ) : |shape n t|≤1/2 := by
  rw [shape]
  rcases ends h t with u|u
  · rw [tiltOff (.inr u),zero_sub,abs_neg]
    exact tiltBound _
  rw [tiltOff (.inr u),sub_zero]
  exact tiltBound _

theorem excess (h : 2≤n) (he : 0<e) (hu : e≤1) :
    n*(prim (mean (shape n) e) 1-1) ∈ Icc ((391/3840)*e^2) ((3211/18432)*e^2) := by
  obtain ⟨l,r⟩ := compare (shapeSmooth n).continuous (amplitude h) he hu
  have j := congrArg (fun s : ℝ => e^2*s) (second h)
  have k : 0≤n := by linarith
  constructor
  · linarith only [j,mul_le_mul_of_nonneg_left l k,mul_le_mul_of_nonneg_left moment.1 (sq_nonneg e)]
  linarith only [j,mul_le_mul_of_nonneg_left r k,mul_le_mul_of_nonneg_left moment.2 (sq_nonneg e)]

theorem narrow (h : 2≤n) (hu : n≤2894911/1440000)
    (he : 0<e) (hb : e≤1) (ha : a ∈ Icc (0:ℝ) (1/16)) :
    prim (lens (shade n) e a) 1 ≤ prim (mean (shape n) e) 1 := by
  apply le_of_mul_le_mul_left _ (by linarith : 0<n)
  linarith only [(displacement h he hb ha).2,(excess h he hb).1,
    mul_le_mul_of_nonneg_left hu (sq_nonneg e)]

theorem noMatch (h : 2≤n) (hu : n<2894911/1440000)
    (he : 0<e) (hb : e≤1) (ha : a ∈ Icc (0:ℝ) (1/16)) :
    prim (lens (shade n) e a) 1 < prim (mean (shape n) e) 1 := by
  apply lt_of_mul_lt_mul_left _ (by linarith : 0≤n)
  linarith only [(displacement h he hb ha).2,(excess h he hb).1,
    mul_lt_mul_of_pos_left hu (pow_pos he 2)]

def limit (n : ℝ) := 7/(60*(n-1))

theorem data (h : 2≤n)
    (wide : 1+7*(16+e^2)/60<n) :
    0<limit n ∧ limit n*(16+e^2)<1 ∧ limit n<1/16 := by
  have hn : 0<n-1 := by linarith
  have l : 0<limit n := by unfold limit; positivity
  have k : limit n*(16+e^2)<1 := by
    rw [limit,div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]
    linarith
  exact ⟨l,k,by linarith [mul_nonneg l.le (sq_nonneg e)]⟩

theorem wideEnough (he : 0<e) (hb : e≤1) (h : 3≤n) :
    1+7*(16+e^2)/60<n := by linarith [pow_le_pow_left₀ he.le hb 2]

theorem cross (h : 2≤n) (he : 0<e) (hb : e≤1) (wide : 1+7*(16+e^2)/60<n) :
    prim (mean (shape n) e) 1 < prim (lens (shade n) e (limit n)) 1 := by
  obtain ⟨l,_,k⟩ := data h wide
  have v := (displacement h he hb ⟨l.le,k.le⟩).1
  have t : limit n*(n-1)=7/60 := by
    have p : 0<n-1 := by linarith
    unfold limit
    field_simp
  apply lt_of_mul_lt_mul_left _ (by linarith : 0≤n)
  linarith only [v,(excess h he hb).2,congrArg (fun x : ℝ => x*e^2) t, pow_pos he 2]

end Edge
end Beam
