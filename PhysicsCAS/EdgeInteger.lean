module

public import PhysicsCAS.EdgeThreshold

/-! The least positive integral edge rate is three throughout the entire amplitude range. -/
@[expose] public section
noncomputable section
namespace Beam
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 2300000

open Pulse
namespace Edge

variable {n e : ℝ}

theorem limitBound (h : 2≤n) (wide : 1+7*(16+e^2)/60<n) :
    limit n ∈ Ioo 0 (maxTune e) := by
  obtain ⟨l,p,_⟩ := data h wide
  have q := (peakRange e).1
  have r : peak e≤16+e^2 := by linarith [(peakRange e).2,sq_nonneg e]
  refine ⟨l,?_⟩
  rw [maxTune,lt_div_iff₀ (by linarith)]
  exact (mul_le_mul_of_nonneg_left r l.le).trans_lt p

theorem certified (h : 2≤n) (he : 0<e) (hu : e≤1) (wide : 1+7*(16+e^2)/60<n) :
    ∃! a, a ∈ Ioo 0 (limit n) ∧ Solution n e a := by
  have l := limitBound h wide
  obtain ⟨a,p,m⟩ := strictRoot h he hu (Ioo_subset_Icc_self l) (cross h he hu wide)
  exact ⟨a,⟨p,m⟩,fun _ z => unique h he hu z.2.toMatch m.toMatch⟩

theorem allLarge (he : 0<e) (hu : e≤1) (h : 3≤n) :
    ∃! a, a ∈ Ioo 0 (limit n) ∧ Solution n e a :=
  certified (by linarith) he hu (wideEnough he hu h)

theorem integer (he : 0<e) (hu : e≤1) (j : ℕ) (k : 0<j) :
    ((∃ a, Match j e a) ↔ 3≤j) ∧
    ((∃! a, Solution j e a) ↔ 3≤j) := by
  have necessary (m : ∃ a, Match j e a) : 3≤j := by
    by_contra! u
    have l : j=1 ∨ j=2 := by omega
    rcases l with rfl|rfl
    · norm_num at m
      exact unitImpossible he m
    exact impossible (by norm_num) (by norm_num) he hu m
  have possible (p : 3≤j) : ∃! a, Solution j e a := by
    have r : 3≤(j:ℝ) := by exact_mod_cast p
    obtain ⟨a,⟨_,m⟩,_⟩ := allLarge he hu r
    exact ⟨a,m,fun _ t => unique (by linarith) he hu t.toMatch m.toMatch⟩
  have weaker : (∃! a, Solution j e a) → ∃ a, Match j e a := by
    rintro ⟨a,z,_⟩
    exact ⟨a,z.toMatch⟩
  exact ⟨⟨necessary,fun p => weaker (possible p)⟩,⟨fun v => necessary (weaker v),possible⟩⟩

theorem criticalRange (he : 0<e) (hu : e≤1) :
    critical e ∈ Ioc 2 (1+7*(16+e^2)/60) := by
  constructor
  · by_contra! r
    exact impossible le_rfl (by norm_num) he hu ((realThreshold le_rfl he hu).mpr r).exists
  by_contra! r
  obtain ⟨s,l,u⟩ := exists_between r
  have h : 2≤s := by linarith [sq_nonneg e]
  obtain ⟨a,⟨_,m⟩,_⟩ := certified h he hu l
  exact u.not_ge (le_of_lt ((smoothThreshold h he hu).mp
    ⟨a,m,fun _ v => unique h he hu v.toMatch m.toMatch⟩))

theorem atBoundary (he : 0<e) (hu : e≤1) :
    Match (critical e) e (maxTune e) ∧ ¬∃ a, Solution (critical e) e a := by
  let n := critical e
  have h : 2≤n := (criticalRange he hu).1.le
  obtain ⟨a,m,_⟩ := (realThreshold h he hu).mpr le_rfl
  have k : ¬∃ a, Solution n e a := by
    rintro ⟨b,p⟩
    exact (lt_irrefl n) ((smoothThreshold h he hu).mp
      ⟨b,p,fun _ v => unique h he hu v.toMatch p.toMatch⟩)
  have eq : a=maxTune e := by
    rcases (realCap h he m).eq_or_lt with r|r
    · exact r
    have c := regular h he hu ⟨(negativeImpossible h he hu m).le,r⟩
    exact (k ⟨a,m,c,c.realize (separatedGate h) m.equal⟩).elim
  exact ⟨eq ▸ m,k⟩

end Edge
end Beam
