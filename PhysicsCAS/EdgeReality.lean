module

public import PhysicsCAS.EdgeBox
public import PhysicsCAS.BeamSource

/-! Necessary conditions for any real square root in this family. No fixed sign, regularity or branch of the Maxwell field is assumed. -/
@[expose] public section
noncomputable section
namespace Beam
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 2300000

open Pulse
namespace Edge

variable {n e a : ℝ}

structure Match (n e a : ℝ) : Prop where
  positive : ∀ s, 0<cover (shade n) e a s
  equal : output (shade n) e a=prim (mean (shape n) e) 1
  realField : ∃ A : ℝ → ℝ, ∀ s, (weight (shape n) e s - A s^2)*cover (shade n) e a s=
    -(a*e^2*deriv (deriv (shade n)) s)

theorem negativeJet (h : 2≤n) :
    ∃ s, deriv (shape n) s=n ∧ deriv (deriv (shade n)) s= -16*n^2 := by
  have nh : 0<n := by linarith
  let s : ℝ := (5/8)/n
  have q : n*s=5/8 := by rw [show s=5/8/n from rfl,mul_div_cancel₀ _ nh.ne']
  have r : 1<n*(1-s) := by linarith
  refine ⟨s,?_,?_⟩
  · have i := hasDerivAt_id' s
    have hm : n*s ∈ Ioo (1/4:ℝ) (3/4) := by rw [q]; constructor <;> norm_num
    apply HasDerivAt.deriv
    convert ((tiltTop hm).comp s (i.const_mul n)).sub
      ((tiltSide r).comp s ((i.const_sub 1).const_mul n)) using 1
    · rfl
    ring
  have a : accel (5/8)= -16 := by
    rw [accel,smoothPulse.loc _ (.inr (by norm_num : (1:ℝ)≤4*(5/8)-1)),
      smoothPulse.top _ (show 4*(5/8)-2 ∈ Icc (1/4:ℝ) (3/4) by constructor <;> norm_num)]
    ring
  rw [shadeAccel,q,a,accelOff (by intro w; linarith [w.2] : n*(1-s) ∉ Ioo (1/4:ℝ) (3/4))]
  ring

theorem ceiling (h : 2≤n) (he : 0<e) (m : Match n e a) : a≤1/16 := by
  obtain ⟨s,live,j⟩ := negativeJet h
  obtain ⟨A,q⟩ := m.realField
  have r := q s
  rw [weight,live,j] at r
  by_contra! k
  have low : 0<e^2*n^2 := by
    have hn : 0<n := by linarith
    positivity
  have high : cover (shade n) e a s ≤ 1 := by
    rw [cover]
    exact sub_le_self _ (mul_nonneg (mul_nonneg (by linarith : 0≤a) (sq_nonneg _))
      (shadeRange h s).1)
  linarith only [r,mul_nonneg (sq_nonneg (A s)) (m.positive s).le,
    mul_le_mul_of_nonneg_left high low.le,mul_lt_mul_of_pos_right k low]

theorem negativeImpossible (h : 2≤n) (he : 0<e) (hu : e≤1) (m : Match n e a) : 0<a := by
  by_contra! k
  have b (s : ℝ) : 1≤cover (shade n) e a s := by
    rw [cover]
    linarith only [mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg k (sq_nonneg e)) (shadeRange h s).1]
  have c : Continuous (lens (shade n) e a) :=
    continuous_const.div
      ((show Continuous (cover (shade n) e a) by
        have := (shadeSmooth n).continuous; unfold cover; fun_prop).pow 2)
      (fun t => pow_ne_zero 2 (m.positive t).ne')
  have j : output (shade n) e a≤prim (fun _ => 1) 1 := by
    apply intervalIntegral.integral_mono_on zero_le_one (c.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)
    intro t _
    dsimp only [lens]
    rw [div_le_iff₀ (pow_pos (m.positive t) 2),one_mul]
    exact one_le_pow₀ (b t)
  rw [m.equal,show prim (fun _ => 1) 1=1 by simp [prim]] at j
  linarith only [mul_le_mul_of_nonneg_left j (show 0≤n by linarith), (excess h he hu).1,pow_pos he 2]

theorem impossible (h : 2≤n) (u : n<2894911/1440000) (he : 0<e) (hu : e≤1) :
    ¬∃ a, Match n e a := by
  rintro ⟨a,m⟩
  have r := noMatch h u he hu ⟨(negativeImpossible h he hu m).le,ceiling h he m⟩
  exact r.ne m.equal

theorem unitImpossible (he : 0<e) : ¬∃ a, Match 1 e a := by
  rintro ⟨a,m⟩
  have s : shade 1=fun _ => 0 := by
    funext t; simp [shade,rampMirror]
  have y := m.equal
  rw [s,show output (fun _ => 0) e a=1 by simp [output,prim,lens,cover]] at y
  have c : Continuous (mean (shape 1) e) := by
    have := (shapeSmooth 1).continuous
    unfold mean; fun_prop
  have z : shape 1 (1/4)= -1/2 := by
    norm_num [shape,tilt,show plateau (1/4)=1 from smoothPulse.top _
      (by constructor <;> norm_num),show plateau (3/4)=1 from smoothPulse.top _
      (by constructor <;> norm_num)]
  have p : prim (fun _ => (1:ℝ)) 1<prim (mean (shape 1) e) 1 := by
    refine primStrict continuous_const c (fun t _ => one_le_cosh _) ?_
    refine ⟨1/4,by constructor <;> norm_num,one_lt_cosh.mpr ?_⟩
    rw [z]
    exact mul_ne_zero (by positivity) (by norm_num)
  rw [show prim (fun _ => 1) 1=1 by simp [prim]] at p
  exact p.ne y

end Edge
end Beam
