module

public import PhysicsCAS.Gain
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option maxHeartbeats 2800000
@[expose] public section
noncomputable section
namespace CopyBound.Gain
open Matrix Finset Nearest Half
open scoped ComplexConjugate

/-! Exact summaries with independent closed error intervals.
Smallest |m| and largest p can occur together. -/

structure Box where
  low : ℝ
  high : ℝ
  x : ℝ
  X : ℝ
  y : ℝ
  Y : ℝ

namespace Box

variable (b : Box)

def Valid := b.low≤b.high ∧ b.x≤b.X ∧ b.y≤b.Y

def member (m : ℂ) := m.re ∈ Set.Icc b.x b.X ∧ m.im ∈ Set.Icc b.y b.Y
def accepts (Q : Tensor) :=
  Q.IsSymm ∧ Q.trace=0 ∧ power Q ∈ Set.Icc b.low b.high ∧ b.member (I₂ Q)

def nearest : ℂ := ⟨max b.x (min 0 b.X),max b.y (min 0 b.Y)⟩

def readings := {l : ℝ | ∃ Q, b.accepts Q ∧ IsLeast (Errors Q) l}

def MayFit (u k : ℝ) :=
  ∃ Q, b.accepts Q ∧ Feasible Q (u+k*power Q)

def MayMiss (u k : ℝ) :=
  ∃ Q, b.accepts Q ∧ ¬Feasible Q (u+k*power Q)

theorem contains (v : b.Valid) : b.member b.nearest := by
  exact ⟨⟨le_max_left _ _,max_le v.2.1 (min_le_right _ _)⟩,
    le_max_left _ _,max_le v.2.2 (min_le_right _ _)⟩

theorem clip {a A t : ℝ} (m : t ∈ Set.Icc a A) :
    max a (min 0 A) * max a (min 0 A) ≤ t*t := by
  obtain ⟨l,u⟩ := m
  by_cases z : 0≤A
  · rw [min_eq_left z]
    rcases le_total a 0 with p|p
    · rw [max_eq_right p]; nlinarith
    rw [max_eq_left p]; nlinarith
  rw [min_eq_right (le_of_not_ge z),max_eq_right (l.trans u)]
  nlinarith

theorem minimum {m : ℂ} (h : b.member m) : ‖b.nearest‖≤‖m‖ := by
  have u : ‖b.nearest‖^2≤‖m‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,Complex.sq_norm,Complex.normSq_apply]
    exact add_le_add (clip h.1) (clip h.2)
  nlinarith [norm_nonneg m]

theorem consistent {Q : Tensor} (h : b.accepts Q) : ‖b.nearest‖≤b.high :=
  (b.minimum h.2.2.2).trans ((trace_norm h.1).trans h.2.2.1.2)

theorem corner (v : b.Valid) {Q : Tensor} (h : Data Q b.high b.nearest) : b.accepts Q :=
  ⟨h.1,h.2.1,by rw [h.2.2.1];exact ⟨v.1,le_rfl⟩,
    by rw [h.2.2.2];exact b.contains v⟩

theorem full (v : b.Valid) (l : ℝ) :
    l∈b.readings ↔ ‖b.nearest‖≤b.high ∧ 0≤l ∧ l≤radius b.high b.nearest := by
  constructor
  · rintro ⟨Q,h,e⟩
    have g := (spectrum (power Q) (I₂ Q) l).mp
      ⟨Q,⟨h.1,h.2.1,rfl,rfl⟩,e⟩
    refine ⟨b.consistent h,g.2.1,g.2.2.trans ?_⟩
    unfold radius
    linarith only [h.2.2.1.2,b.minimum h.2.2.2]
  intro e
  obtain ⟨Q,x,y⟩ := (spectrum _ _ _).mpr e
  exact ⟨Q,b.corner v x,y⟩

theorem may_fit (v : b.Valid) {u k : ℝ} (a : 0≤u) (f : 0≤k) :
    b.MayFit u k ↔ ‖b.nearest‖≤b.high := by
  constructor
  · rintro ⟨Q,h,_⟩
    exact b.consistent h
  intro h
  have p := (norm_nonneg _).trans h
  obtain ⟨Q,d,w⟩ := (some_fit b.high b.nearest (u+k*b.high)).mpr ⟨h,by positivity⟩
  exact ⟨Q,b.corner v d,by rw [d.2.2.1];exact w⟩

theorem may_miss (v : b.Valid) {u : ℝ} (a : 0≤u) (k : ℝ) :
    b.MayMiss u k ↔ ‖b.nearest‖≤b.high ∧ u+k*b.high<radius b.high b.nearest := by
  constructor
  · rintro ⟨Q,h,bad⟩
    have g := ((some_miss (power Q) (I₂ Q) (u+k*power Q)).mp
      ⟨Q,⟨h.1,h.2.1,rfl,rfl⟩,bad⟩).2
    unfold radius at g ⊢
    have l : k≤1/2 := by
      by_contra! w
      linarith only [a,norm_nonneg (I₂ Q),g,mul_le_mul_of_nonneg_right w.le (nonneg Q)]
    have m := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr h.2.2.1.2)
    exact ⟨b.consistent h,by linarith only [g,b.minimum h.2.2.2,m]⟩
  intro h
  obtain ⟨Q,d,w⟩ := (some_miss _ _ _).mpr h
  exact ⟨Q,b.corner v d,by rw [d.2.2.1];exact w⟩

end Box


theorem box_certificate (b : Box) (v : b.Valid) (u k : ℝ) (a : 0≤u) (f : 0≤k) :
    (∀ l : ℝ, l∈b.readings ↔ ‖b.nearest‖≤b.high ∧ 0≤l ∧ l≤radius b.high b.nearest) ∧
    (b.MayFit u k ↔ ‖b.nearest‖≤b.high) ∧
    (b.MayMiss u k ↔ ‖b.nearest‖≤b.high ∧ u+k*b.high<radius b.high b.nearest) :=
  ⟨b.full v,b.may_fit v a f,b.may_miss v a k⟩


/-- Branches involve rational comparisons only once the squared modulus
is known. Keep the sign guard before squaring a strict inequality. -/
theorem readout (b : Box) (v : b.Valid) (u k q : ℝ)
    (a : 0≤u) (f : 0≤k) (d : ‖b.nearest‖^2=q) :
    (∀ l : ℝ, l∈b.readings ↔ (0≤b.high ∧ q≤b.high^2) ∧
      0≤l ∧ l≤b.high/2-Real.sqrt q/4) ∧
    (b.MayFit u k ↔ 0≤b.high ∧ q≤b.high^2) ∧
    (b.MayMiss u k ↔ (0≤b.high ∧ q≤b.high^2) ∧
      0<2*b.high-4*(u+k*b.high) ∧ q<(2*b.high-4*(u+k*b.high))^2) := by
  obtain ⟨c,g,h⟩ := box_certificate b v u k a f
  have n := norm_nonneg b.nearest
  have le (t : ℝ) : ‖b.nearest‖≤t ↔ 0≤t ∧ q≤t^2 := by
    constructor
    · intro z
      exact ⟨n.trans z,d ▸ pow_le_pow_left₀ n z 2⟩
    rintro ⟨w,s⟩
    nlinarith
  have lt (t : ℝ) : ‖b.nearest‖<t ↔ 0<t ∧ q<t^2 := by
    constructor
    · intro z
      exact ⟨n.trans_lt z,by nlinarith⟩
    rintro ⟨w,s⟩
    nlinarith
  refine ⟨fun l => ?_,g.trans (le _),?_⟩
  · have z : Real.sqrt q=‖b.nearest‖ := by rw [←d,Real.sqrt_sq n]
    rw [c,le,radius,z]
  rw [h,le,←lt,radius]
  exact and_congr_right' (by constructor <;> intro e <;> linarith only [e])


end CopyBound.Gain
