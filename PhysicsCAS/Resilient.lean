module

public import PhysicsCAS.Collision
public import Mathlib.Data.Finset.Card

/-! Pair witnesses for robust experimental design. -/
@[expose] public section
noncomputable section
namespace Resilient

/-- An unknown reading can be shared precisely at and below the closed threshold. -/
theorem overlap (a b r : ℝ) :
    (∃ y : ℝ, |y-a| ≤ r ∧ |y-b| ≤ r) ↔ |a-b| ≤ 2*r := by
  simp only [abs_le]
  constructor
  · rintro ⟨y, ⟨h₁,h₂⟩, ⟨h₃,h₄⟩⟩
    constructor <;> linarith
  · rintro ⟨h₁,h₂⟩
    refine ⟨(a+b)/2, ?_⟩
    constructor <;> constructor <;> linarith

/-- The unresolved groups can be split between two remaining failure budgets. -/
theorem hide {G : Type} [DecidableEq G] (s : Finset G) (m n : ℕ)
    (h : s.card ≤ m+n) :
    ∃ a b : Finset G, a.card ≤ m ∧ b.card ≤ n ∧ s ⊆ a ∪ b := by
  obtain ⟨a, ha, hc⟩ := Finset.exists_subset_card_eq (min_le_right m s.card)
  refine ⟨a, s \ a, hc.le.trans (min_le_left _ _), ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset ha, hc]
    omega
  · intro x hx
    by_cases hx' : x ∈ a
    · exact Finset.mem_union_left _ hx'
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx,hx'⟩)

/-- A larger set cannot be covered by both failure masks together. -/
theorem expose {G : Type} [DecidableEq G] (s a b : Finset G)
    (h : a.card + b.card < s.card) : ¬ s ⊆ a ∪ b := by
  intro sub
  exact (not_le.mpr h) ((Finset.card_le_card sub).trans (Finset.card_union_le a b))

/-- Dropping groups outside a dual support preserves the bound. -/
theorem branch {G : Type} [DecidableEq G] (s a : Finset G) (valid : G → Prop)
    (bound : (∀ i ∈ s, valid i) → False) (after : ∀ i ∈ s, i ∉ a → valid i) :
    ∃ i ∈ s, i ∈ a := by
  by_contra h
  exact bound fun i hi => after i hi fun ha => h ⟨i,hi,ha⟩

/-- The first scale where both histories can agree, given a separating contrast. -/
theorem critical {g r t : ℝ} (hr : 0 < r) :
    g ≤ t*r ↔ g/r ≤ t := (div_le_iff₀ hr).symm

/-- Sign of the deceleration parameter from the measured expansion law. -/
theorem deceleration {p q d : ℝ} (hp : 0 < p) (hq : 2*p*q = d) (hd : d < 0) : q < 0 := by
  by_contra! h
  linarith [mul_nonneg hp.le h]

/-- For two powers, the zero of the deceleration numerator is a ratio. -/
theorem crossing {a b i j x : ℝ} (hb : 0 < b) (hj : 2 < j) :
    (i-2)*a+(j-2)*b*x = 0 ↔ x = (2-i)*a/((j-2)*b) := by
  rw [eq_div_iff (by positivity : (j-2)*b ≠ 0)]
  constructor <;> intro h <;> linarith

open Set

/-- A decreasing derivative ratio orders consecutive secants (Cauchy MVT). -/
theorem secants {F G f g : ℝ → ℝ} {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (df : ∀ x ∈ Icc a c, HasDerivAt F (f x) x)
    (dg : ∀ x ∈ Icc a c, HasDerivAt G (g x) x)
    (hg : ∀ x ∈ Ioo a c, 0 < g x)
    (mono : AntitoneOn (fun x => f x / g x) (Ioo a c))
    (h₁ : G a < G b) (h₂ : G b < G c) :
    (F c - F b) * (G b - G a) ≤ (F b - F a) * (G c - G b) := by
  have pick (u v : ℝ) (hu : a ≤ u) (hv : v ≤ c) (huv : u < v) (h : G u < G v) :
      ∃ t ∈ Ioo u v, (F v - F u) / (G v - G u) = f t / g t := by
    have sub := Icc_subset_Icc hu hv
    obtain ⟨t,ht,e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F f huv
      (fun x hx => (df x (sub hx)).continuousAt.continuousWithinAt)
      (fun x hx => df x (sub (mem_Icc_of_Ioo hx))) G g
      (fun x hx => (dg x (sub hx)).continuousAt.continuousWithinAt)
      (fun x hx => dg x (sub (mem_Icc_of_Ioo hx)))
    refine ⟨t,ht,?_⟩
    rw [div_eq_div_iff (sub_pos.mpr h).ne' (hg t ⟨hu.trans_lt ht.1, ht.2.trans_le hv⟩).ne']
    linarith
  obtain ⟨s,hs,es⟩ := pick a b le_rfl hbc.le hab h₁
  obtain ⟨t,ht,et⟩ := pick b c hab.le le_rfl hbc h₂
  rw [← div_le_div_iff₀ (sub_pos.mpr h₂) (sub_pos.mpr h₁), es, et]
  exact mono ⟨hs.1, hs.2.trans hbc⟩ ⟨hab.trans ht.1, ht.2⟩ (hs.2.trans ht.1).le

/-- Apply the first secant inequality at the origin to the two first derivatives
after subtracting the initial slope. The result is the premise for another application. -/
theorem derivativeRatio {F G f g : ℝ → ℝ} {c : ℝ} (f0 : F 0 = 0) (g0 : G 0 = 0)
    (df : ∀ x ∈ Icc 0 c, HasDerivAt F (f x) x)
    (dg : ∀ x ∈ Icc 0 c, HasDerivAt G (g x) x)
    (hg : ∀ x ∈ Ioo 0 c, 0 < g x)
    (mono : AntitoneOn (fun x => f x / g x) (Ioo 0 c))
    (inc : StrictMonoOn G (Icc 0 c)) :
    AntitoneOn (fun x => F x / G x) (Ioo 0 c) := by
  intro x hx y hy h
  rcases h.eq_or_lt with rfl | hxy
  · exact le_rfl
  have gc : 0 ∈ Icc (0:ℝ) c := ⟨le_rfl,(hy.1.trans hy.2).le⟩
  have gx := inc gc (mem_Icc_of_Ioo hx) hx.1
  have gy := inc gc (mem_Icc_of_Ioo hy) hy.1
  have hsub := Icc_subset_Icc (le_refl (0:ℝ)) hy.2.le
  have sub := Ioo_subset_Ioo (le_refl (0:ℝ)) hy.2.le
  have h₁ := secants hx.1 hxy (fun t ht => df t (hsub ht)) (fun t ht => dg t (hsub ht))
    (fun t ht => hg t (sub ht)) (mono.mono sub) gx
    (inc (mem_Icc_of_Ioo hx) (mem_Icc_of_Ioo hy) hxy)
  rw [g0] at gx gy
  rw [f0, g0] at h₁
  exact (div_le_div_iff₀ gy gx).mpr (by linarith)

theorem slopeBound {m d D b : ℝ} (hd : 0 < d) (hD : d ≤ D)
    (neg : b < 0) (test : m*d ≤ b) : m ≤ b/D := by
  have hm : m ≤ 0 := by
    by_contra! h
    linarith [mul_pos h hd]
  exact (le_div_iff₀ (hd.trans_le hD)).mpr ((mul_le_mul_of_nonpos_left hD hm).trans test)

end Resilient
