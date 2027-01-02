module

public import PhysicsCAS.BeamStep

/-! An antisymmetric strain and a flat-topped envelope. Their derivatives agree on the ramps in precisely the way needed for a smooth real Maxwell field. -/
@[expose] public section
noncomputable section
namespace Beam
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 2300000

open Pulse

def tilt (t : ℝ) := (t-1/2)*plateau t
def shape (n t : ℝ) := tilt (n*t)-tilt (n*(1-t))
def shade (n t : ℝ) := ramp (n*t)+ramp (n*(1-t))-mass

theorem tiltOff {t : ℝ} (a : t≤0 ∨ 1≤t) : tilt t=0 := by
  simp [tilt,smoothPulse.loc t a]

theorem tiltBound (t : ℝ) : |tilt t|≤1/2 := by
  by_cases h : t≤0 ∨ 1≤t
  · rw [tiltOff h]; norm_num
  push Not at h
  rw [tilt,abs_mul,abs_of_nonneg (plateauUnit t).1]
  exact (mul_le_of_le_one_right (abs_nonneg _) (plateauUnit t).2).trans
    (by rw [abs_le]; constructor <;> linarith)

theorem tiltSmooth : ContDiff ℝ ∞ tilt := by
  have h := smoothPulse.smooth
  unfold tilt
  fun_prop

theorem shadeSmooth (n : ℝ) : ContDiff ℝ ∞ (shade n) := by
  have h := rampSmooth
  unfold shade
  fun_prop

theorem shapeSmooth (n : ℝ) : ContDiff ℝ ∞ (shape n) := by
  have h := tiltSmooth
  unfold shape
  fun_prop

theorem tiltSide {t : ℝ} (h : 1<t) : HasDerivAt tilt 0 t := by
  apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds h] with u hu using tiltOff (.inr (le_of_lt hu))

theorem tiltTop {t : ℝ} (h : t ∈ Ioo (1/4:ℝ) (3/4)) : HasDerivAt tilt 1 t := by
  apply ((hasDerivAt_id' t).sub_const (1/2)).congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds h.1 h.2] with u hu
  simp [tilt,smoothPulse.top u (Ioo_subset_Icc_self hu)]

theorem shadeJet (n t : ℝ) :
    HasDerivAt (shade n) (n*(deriv ramp (n*t)-deriv ramp (n*(1-t)))) t := by
  have h := (rampSmooth.differentiable (by simp))
  have i := hasDerivAt_id' t
  convert (((h _).hasDerivAt.comp t (i.const_mul n)).add
    ((h _).hasDerivAt.comp t ((i.const_sub 1).const_mul n))).sub_const mass using 1
  · rfl
  ring

theorem shadeAccel (n t : ℝ) :
    deriv (deriv (shade n)) t=n^2*(accel (n*t)+accel (n*(1-t))) := by
  rw [show deriv (shade n)=fun t => n*(deriv ramp (n*t)-deriv ramp (n*(1-t))) from
    funext fun t => (shadeJet n t).deriv]
  apply HasDerivAt.deriv
  have i := hasDerivAt_id' t
  convert (((accelJet _).comp t (i.const_mul n)).sub
    ((accelJet _).comp t ((i.const_sub 1).const_mul n))).const_mul n using 1
  · rfl
  ring

theorem accelOff {t : ℝ} (h : t ∉ Ioo (1/4:ℝ) (3/4)) : accel t=0 := by
  rw [mem_Ioo,not_and_or] at h
  unfold accel
  rcases h with h|h
  · rw [smoothPulse.loc _ (.inl (by linarith)),smoothPulse.loc _ (.inl (by linarith))]
    ring
  rw [smoothPulse.loc _ (.inr (by linarith)),smoothPulse.loc _ (.inr (by linarith))]
  ring

theorem accelBound (t : ℝ) : |accel t|≤16 := by
  obtain ⟨l,r⟩ := plateauUnit (4*t-1)
  obtain ⟨k,m⟩ := plateauUnit (4*t-2)
  rw [accel,abs_le]
  constructor <;> linarith

structure Gate (n : ℝ) (f g : ℝ → ℝ) : Prop where
  wide : 2≤n
  fs : ContDiff ℝ ∞ f
  gs : ContDiff ℝ ∞ g
  localized : Within f ∧ Within g
  reflect : ∀ s, f (1-s)= -f s
  small : ∀ s, |f s|≤1/2
  unit : ∀ s, g s ∈ Icc 0 1
  middle : ∀ s ∈ Icc (1/n) (1-1/n), f s=0 ∧ 1/2≤g s
  bend : ∀ s, |deriv (deriv g) s|≤16*n^2
  active : ∀ s, deriv (deriv g) s≠0 → deriv f s=n
  peak : deriv f (1/2/n)=n

variable {n : ℝ} (hn : 2≤n)
include hn

theorem support (t : ℝ) (h : t≤0 ∨ 1≤t) : shape n t=0 ∧ shade n t=0 := by
  have u : 0<n := by linarith
  unfold shape shade
  rcases h with h|h
  · have a : n*t≤0 := mul_nonpos_of_nonneg_of_nonpos u.le h
    have b : 1≤n*(1-t) := by nlinarith
    rw [tiltOff (.inl a),tiltOff (.inr b),rampZero (by linarith : n*t≤1/4),
        rampFull (by linarith : 3/4≤n*(1-t))]
    simp
  have b : n*(1-t)≤0 := mul_nonpos_of_nonneg_of_nonpos u.le (by linarith)
  have a : 1≤n*t := by nlinarith
  rw [tiltOff (.inl b),tiltOff (.inr a),rampZero (by linarith : n*(1-t)≤1/4),
      rampFull (by linarith : 3/4≤n*t)]
  simp

theorem activeJet {t : ℝ} (h : n*t ∈ Ioo (1/4:ℝ) (3/4) ∨ n*(1-t) ∈ Ioo (1/4:ℝ) (3/4)) :
    deriv (shape n) t=n := by
  apply HasDerivAt.deriv
  have i := hasDerivAt_id' t
  rcases h with h|h
  · have r := tiltSide (by linarith [h.2] : 1<n*(1-t))
    convert ((tiltTop h).comp t (i.const_mul n)).sub
      (r.comp t ((i.const_sub 1).const_mul n)) using 1
    · rfl
    ring
  have l := tiltSide (by linarith [h.2] : 1<n*t)
  convert (l.comp t (i.const_mul n)).sub
    ((tiltTop h).comp t ((i.const_sub 1).const_mul n)) using 1
  · rfl
  ring

theorem separatedGate : Gate n (shape n) (shade n) := by
  have h : 0<n := by linarith
  have side (s : ℝ) : 1≤n*s ∨ 1≤n*(1-s) := by by_contra! k; linarith
  have off (t : ℝ) (a : 1≤t) := accelOff (t:=t) (by intro u; linarith [u.2])
  refine ⟨hn,shapeSmooth _,shadeSmooth _,
    ⟨fun s k => (support hn s k).1,fun s k => (support hn s k).2⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · intro s
    simp [shape]
  · intro s
    unfold shape
    rcases side s with l|l
    · rw [tiltOff (.inr l),zero_sub,abs_neg]; exact tiltBound _
    rw [tiltOff (.inr l),sub_zero]; exact tiltBound _
  · intro s
    unfold shade
    rcases side s with l|l
    · rw [rampFull (by linarith : 3/4≤n*s),add_sub_cancel_left]
      exact ⟨(rampRange _).1,(rampRange _).2.trans massRange.2⟩
    rw [rampFull (by linarith : 3/4≤n*(1-s)),add_sub_cancel_right]
    exact ⟨(rampRange _).1,(rampRange _).2.trans massRange.2⟩
  · intro s hs
    have a : 1≤n*s := by rw [mul_comm]; exact (div_le_iff₀ h).mp hs.1
    have b : 1≤n*(1-s) := by rw [mul_comm,← div_le_iff₀ h]; linarith [hs.2]
    unfold shape shade
    rw [tiltOff (.inr a),tiltOff (.inr b),rampFull (by linarith : 3/4≤n*s),
      rampFull (by linarith : 3/4≤n*(1-s)),add_sub_cancel_left,sub_self]
    exact ⟨rfl,massRange.1⟩
  · intro s
    rw [shadeAccel,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm (16:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rcases side s with l|l
    · rw [off _ l,zero_add]; exact accelBound _
    rw [off _ l,add_zero]; exact accelBound _
  · intro s ne
    apply activeJet hn
    by_contra! r
    rw [shadeAccel,accelOff r.1,accelOff r.2,add_zero,mul_zero] at ne
    exact ne rfl
  · apply activeJet hn
    left
    rw [mul_div_cancel₀ _ h.ne']
    constructor <;> norm_num

omit hn in
theorem makeGate (hp : 4≤n) : Gate n (shape n) (shade n) :=
  separatedGate (by linarith)

end Beam
