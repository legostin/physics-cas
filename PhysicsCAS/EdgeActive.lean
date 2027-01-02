module

public import PhysicsCAS.EdgePeak

/-! Pointwise reality is equivalent to a single scalar bound. The signed formula is smooth strictly below that bound. -/
@[expose] public section
noncomputable section
namespace Beam
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 2300000

open Pulse
namespace Edge

variable {n e a : ℝ}

theorem branchFactor (h : 2≤n) {s t : ℝ} (v : 0<cover (shade n) e a s)
    (k : shade n s=ramp t) (u : deriv (deriv (shade n)) s=n^2*accel t) :
    factor (shade n) n e a s*cover (shade n) e a s=1-a*obstacle e t := by
  have p : 0<n := by linarith
  rw [factor,u,obstacle,add_mul,one_mul,
    show a*(n^2*accel t)/(n^2*cover (shade n) e a s)*cover (shade n) e a s=a*accel t by
      field_simp]
  rw [cover,k]
  ring

theorem atPeak (h : 2≤n) (e : ℝ) :
    ∃ s, ∃ t, obstacle e t=peak e ∧ shade n s=ramp t ∧
      deriv (deriv (shade n)) s=n^2*accel t := by
  obtain ⟨t,u,v⟩ := (attained e).1
  have p : 0<n := by linarith
  have y : n*(t/n)=t := mul_div_cancel₀ _ p.ne'
  have z : 1≤n*(1-t/n) := by linarith [u.2]
  refine ⟨t/n,t,v,?_,?_⟩
  · rw [shade,y,rampFull (by linarith : 3/4≤n*(1-t/n)),add_sub_cancel_right]
  rw [shadeAccel,y,accelOff (by intro w;linarith [w.2] : n*(1-t/n) ∉ Ioo (1/4:ℝ) (3/4)),add_zero]

theorem face (h : 2≤n) (p : ∀ s, 0<cover (shade n) e a s) :
    ∃ s, factor (shade n) n e a s * cover (shade n) e a s=1-a*peak e := by
  obtain ⟨s,t,r,k,u⟩ := atPeak h e
  exact ⟨s,by rw [branchFactor h (p s) k u,r]⟩

theorem regularBound (h : 2≤n) (m : Regular n e a (shade n)) : a<maxTune e := by
  obtain ⟨s,r⟩ := face h m.positive
  rw [maxTune,lt_div_iff₀ (by linarith [(peakRange e).1])]
  linarith only [r,mul_pos (m.valid s) (m.positive s)]

theorem realCap (h : 2≤n) (he : 0<e) (m : Match n e a) : a≤maxTune e := by
  obtain ⟨s,r⟩ := face h m.positive
  have p := m.positive s
  have l : 0<n := by linarith
  have q : 0≤factor (shade n) n e a s := by
    by_cases k : deriv (deriv (shade n)) s=0
    · simp [factor,k]
    have g := (separatedGate h).active s k
    obtain ⟨A,y⟩ := m.realField
    have w := y s
    rw [weight,g] at w
    rw [factor,add_comm,←neg_le_iff_add_nonneg,le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ (pow_pos he 2)
    linarith only [w,mul_nonneg (sq_nonneg (A s)) p.le]
  rw [maxTune,le_div_iff₀ (by linarith [(peakRange e).1])]
  linarith only [r,mul_nonneg q p.le]

theorem lowerFactor (h : 2≤n) {s : ℝ} (k : 0≤a) (p : 0<cover (shade n) e a s) :
    1-a*peak e≤factor (shade n) n e a s * cover (shade n) e a s := by
  obtain ⟨t,u,v⟩ := branch h s
  rw [branchFactor h p u v]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (belowPeak e t) k) _

theorem regular (h : 2≤n) (he : 0<e) (hu : e≤1) (k : a ∈ Ico 0 (maxTune e)) :
    Regular n e a (shade n) := by
  have p := positiveCover h he hu (Ico_subset_Icc_self k)
  refine ⟨he,p,fun s => ?_⟩
  have z := (lt_div_iff₀ (by linarith [(peakRange e).1] : 0<peak e)).mp k.2
  have v := (sub_pos.mpr z).trans_le (lowerFactor h k.1 (p s))
  exact pos_of_mul_pos_left v (p s).le

theorem existsField (h : 2≤n) (he : 0<e) (hu : e≤1) (k : a ∈ Icc 0 (maxTune e))
    (r : output (shade n) e a=prim (mean (shape n) e) 1) : Match n e a := by
  have p := positiveCover h he hu k
  refine ⟨p,r,source (shape n) (shade n) n e a,fun s => nonnegativeBalance (separatedGate h) (p s) ?_⟩
  have z := (le_div_iff₀ (by linarith [(peakRange e).1] : 0<peak e)).mp k.2
  have v := (sub_nonneg.mpr z).trans (lowerFactor h k.1 (p s))
  exact nonneg_of_mul_nonneg_left v (p s)

end Edge
end Beam
