module

public import PhysicsCAS.EdgeReality

/-! The exact obstacle to a real Maxwell field is a maximum on one end of the profile. -/
@[expose] public section
noncomputable section
namespace Beam
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 2300000

open Pulse
namespace Edge

variable {n e a : ℝ}

def obstacle (e t : ℝ) := e^2*ramp t-accel t
def peak (e : ℝ) := sSup (obstacle e '' Icc (0:ℝ) 1)
def maxTune (e : ℝ) := 1/peak e

theorem attained (e : ℝ) : IsGreatest (obstacle e '' Icc (0:ℝ) 1) (peak e) := by
  have c : Continuous (obstacle e) := by
    have := rampSmooth.continuous
    have := smoothPulse.smooth.continuous
    unfold obstacle accel; fun_prop
  obtain ⟨t,h,v⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) c.continuousOn
  have g : IsGreatest (obstacle e '' Icc (0:ℝ) 1) (obstacle e t) := by
    refine ⟨mem_image_of_mem _ h,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact v hx
  rw [peak,g.csSup_eq]
  exact g

theorem belowPeak (e t : ℝ) : obstacle e t ≤ peak e := by
  apply (attained e).2
  rcases lt_or_ge t 0 with l|l
  · refine ⟨0,left_mem_Icc.mpr zero_le_one,?_⟩
    rw [obstacle,obstacle,rampZero (by norm_num : (0:ℝ)≤1/4),rampZero (by linarith : t≤1/4),
      accelOff (by norm_num : (0:ℝ) ∉ Ioo (1/4:ℝ) (3/4)), accelOff (by intro z; linarith [z.1])]
  rcases le_or_gt t 1 with u|u
  · exact mem_image_of_mem _ ⟨l,u⟩
  refine ⟨1,right_mem_Icc.mpr zero_le_one,?_⟩
  rw [obstacle,obstacle,rampFull (by norm_num : (3:ℝ)/4≤1),rampFull (by linarith : 3/4≤t),
      accelOff (by norm_num : (1:ℝ) ∉ Ioo (1/4:ℝ) (3/4)), accelOff (by intro z; linarith [z.2])]

theorem peakRange (e : ℝ) : peak e ∈ Icc 16 (16+3/4*e^2) := by
  constructor
  · have h : accel (5/8)= -16 := by
      rw [accel,smoothPulse.loc _ (.inr (by norm_num : (1:ℝ)≤4*(5/8)-1)),
        smoothPulse.top _ (show 4*(5/8)-2 ∈ Icc (1/4:ℝ) (3/4) by constructor <;> norm_num)]
      ring
    apply le_trans _ (belowPeak e (5/8))
    rw [obstacle,h]
    linarith [mul_nonneg (sq_nonneg e) (rampRange (5/8)).1]
  obtain ⟨t,_,r⟩ := (attained e).1
  rw [←r,obstacle]
  have m := (rampRange t).2
  rw [trueMass] at m
  linarith [(abs_le.mp (accelBound t)).1,mul_le_mul_of_nonneg_left m (sq_nonneg e)]

theorem maxRange (e : ℝ) : maxTune e ∈ Ioc (0:ℝ) (1/16) := by
  have p := (peakRange e).1
  exact ⟨one_div_pos.mpr (by linarith),one_div_le_one_div_of_le (by norm_num) p⟩

theorem positiveCover (h : 2≤n) (he : 0<e) (hu : e≤1) (k : a ∈ Icc 0 (maxTune e)) (s : ℝ) :
    0<cover (shade n) e a s := by
  have p := bounds he hu ⟨k.1,k.2.trans (maxRange e).2⟩ (shadeRange h s)
  unfold cover
  linarith [p.2]

theorem branch (h : 2≤n) (s : ℝ) :
    ∃ t, shade n s=ramp t ∧ deriv (deriv (shade n)) s=n^2*accel t := by
  rw [shade,shadeAccel]
  rcases ends h s with k|k
  · exact ⟨n*(1-s),by rw [rampFull (by linarith : 3/4≤n*s),add_sub_cancel_left],
      by rw [accelOff (by intro v;linarith [v.2] : n*s ∉ Ioo (1/4:ℝ) (3/4)),zero_add]⟩
  exact ⟨n*s,by rw [rampFull (by linarith : 3/4≤n*(1-s)),add_sub_cancel_right],
    by rw [accelOff (by intro v;linarith [v.2] : n*(1-s) ∉ Ioo (1/4:ℝ) (3/4)),add_zero]⟩

end Edge
end Beam
