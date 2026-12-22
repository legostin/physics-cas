module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-! Four arbitrary separations for exponential responses with one signed
    nuisance line and a free additive background. Distances start at zero
    after translation to the nearest measurement. -/
@[expose] public section
noncomputable section
namespace Layered
open Real Set Finset

def dropAt (d m : ℝ) := 1 - exp (-d*m)
def ratio (t d m : ℝ) := dropAt t m / dropAt d m
def k (t d m : ℝ) := t * exp ((d-t)*m) * dropAt d m - d * dropAt t m
def scale (M b c d : ℝ) := k b d M / k c d M
def base (M b c d : ℝ) := ratio b d M - scale M b c d * ratio c d M
def gap (M b c d m : ℝ) :=
  ratio b d m - scale M b c d * ratio c d m - base M b c d

private def slope (M b c d m : ℝ) := k b d m - scale M b c d * k c d m
private def signAt (M b c d m : ℝ) :=
  b*(d-b)*exp ((c-b)*m) - scale M b c d * c*(d-c)

variable {M b c d t m : ℝ}

theorem drop_pos (hd : 0 < d) (hm : 0 < m) : 0 < dropAt d m :=
  sub_pos.mpr (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hd) hm))

private theorem drop_deriv (t m : ℝ) :
    HasDerivAt (dropAt t) (t*exp (-t*m)) m := by
  convert (((hasDerivAt_id' m).const_mul (-t)).exp).const_sub 1 using 1
  · rfl
  ring

private theorem k_deriv (t d m : ℝ) :
    HasDerivAt (k t d) (t*(d-t)*exp ((d-t)*m)*dropAt d m) m := by
  convert (((((hasDerivAt_id' m).const_mul (d-t)).exp).const_mul t).mul
    (drop_deriv d m)).sub ((drop_deriv t m).const_mul d) using 1
  · rfl
  rw [show -t*m = (d-t)*m + -d*m by ring, exp_add]
  ring

theorem k_pos (ht : 0 < t) (htd : t < d) (hm : 0 < m) : 0 < k t d m := by
  have mono : StrictMonoOn (k t d) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact fun x _ => (k_deriv t d x).continuousAt.continuousWithinAt
    rw [interior_Ici]
    intro x hx
    rw [(k_deriv t d x).deriv]
    exact mul_pos (mul_pos (mul_pos ht (sub_pos.mpr htd)) (exp_pos _))
      (drop_pos (ht.trans htd) hx)
  simpa [k, dropAt] using mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hm.le) hm

private theorem ratio_deriv (t : ℝ) (hd : 0 < d) (hm : 0 < m) :
    HasDerivAt (ratio t d) (exp (-d*m) * k t d m / dropAt d m ^ 2) m := by
  convert (drop_deriv t m).div (drop_deriv d m) (drop_pos hd hm).ne' using 1
  · rfl
  unfold k
  rw [show -t*m = (d-t)*m + -d*m by ring, exp_add]
  ring

private theorem slope_deriv (M b c d m : ℝ) :
    HasDerivAt (slope M b c d)
      (exp ((d-c)*m)*dropAt d m * signAt M b c d m) m := by
  convert (k_deriv b d m).sub ((k_deriv c d m).const_mul (scale M b c d)) using 1
  · rfl
  unfold signAt
  rw [show (d-b)*m = (c-b)*m + (d-c)*m by ring, exp_add]
  ring

private theorem gap_deriv (M b c : ℝ) (hd : 0 < d) (hm : 0 < m) :
    HasDerivAt (gap M b c d) (exp (-d*m) * slope M b c d m / dropAt d m ^ 2) m := by
  convert ((ratio_deriv b hd hm).sub
    ((ratio_deriv c hd hm).const_mul (scale M b c d))).sub_const (base M b c d) using 1
  · rfl
  unfold slope
  ring

private theorem signs (hM : 0 < M) (hb : 0 < b) (hbc : b < c) (hcd : c < d) :
    (∀ x : ℝ, 0 < x → x < M → slope M b c d x < 0) ∧
    (∀ x : ℝ, M < x → 0 < slope M b c d x) := by
  have hd := hb.trans (hbc.trans hcd)
  have zero : slope M b c d 0 = 0 := by simp [slope, k, dropAt]
  have atM : slope M b c d M = 0 := by
    unfold slope scale
    rw [div_mul_cancel₀ _ (k_pos (hb.trans hbc) hcd hM).ne', sub_self]
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_zero hM
    (fun x _ => (slope_deriv M b c d x).continuousAt.continuousWithinAt)
    (zero.trans atM.symm) (fun x _ => slope_deriv M b c d x)
  have root := (mul_eq_zero.mp he).resolve_left
    (mul_pos (exp_pos _) (drop_pos hd hu.1)).ne'
  have mono : StrictMono (signAt M b c d) := by
    intro x y h
    exact sub_lt_sub_right (mul_lt_mul_of_pos_left
      (exp_lt_exp.mpr (mul_lt_mul_of_pos_left h (sub_pos.mpr hbc)))
      (mul_pos hb (sub_pos.mpr (hbc.trans hcd)))) _
  have down : StrictAntiOn (slope M b c d) (Icc 0 u) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
    · exact fun x _ => (slope_deriv M b c d x).continuousAt.continuousWithinAt
    rw [interior_Icc]
    intro x hx
    rw [(slope_deriv M b c d x).deriv]
    exact mul_neg_of_pos_of_neg (mul_pos (exp_pos _) (drop_pos hd hx.1))
      ((mono hx.2).trans_eq root)
  have up : StrictMonoOn (slope M b c d) (Ici u) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · exact fun x _ => (slope_deriv M b c d x).continuousAt.continuousWithinAt
    rw [interior_Ici]
    intro x hx
    rw [(slope_deriv M b c d x).deriv]
    exact mul_pos (mul_pos (exp_pos _) (drop_pos hd (hu.1.trans hx)))
      (root.symm.trans_lt (mono hx))
  constructor
  · intro x hx h
    rcases le_total x u with le | le
    · exact (down ⟨le_rfl,hu.1.le⟩ ⟨hx.le,le⟩ hx).trans_eq zero
    exact (up le hu.2.le h).trans_eq atM
  intro x h
  exact atM.symm.trans_lt (up hu.2.le (hu.2.trans h).le h)

theorem decreasing (hM : 0 < M) (hb : 0 < b) (hbc : b < c) (hcd : c < d) :
    StrictAntiOn (gap M b c d) (Ioc 0 M) := by
  have hd := hb.trans (hbc.trans hcd)
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
  · exact fun _ h => (gap_deriv M b c hd h.1).continuousAt.continuousWithinAt
  rw [interior_Ioc]
  intro m h
  rw [(gap_deriv M b c hd h.1).deriv]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_pos_of_neg (exp_pos _) ((signs hM hb hbc hcd).1 m h.1 h.2))
    (pow_pos (drop_pos hd h.1) _)

theorem increasing (hM : 0 < M) (hb : 0 < b) (hbc : b < c) (hcd : c < d) :
    StrictMonoOn (gap M b c d) (Ici M) := by
  have hd := hb.trans (hbc.trans hcd)
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact fun _ h => (gap_deriv M b c hd (hM.trans_le h)).continuousAt.continuousWithinAt
  rw [interior_Ici]
  intro m h
  have hm := hM.trans h
  rw [(gap_deriv M b c hd hm).deriv]
  exact div_pos (mul_pos (exp_pos _) ((signs hM hb hbc hcd).2 m h))
    (pow_pos (drop_pos hd hm) _)


theorem gap_pos (hM : 0 < M) (hb : 0 < b) (hbc : b < c) (hcd : c < d)
    (hm : 0 < m) (ne : m ≠ M) : 0 < gap M b c d m := by
  have zero : gap M b c d M = 0 := sub_self _
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact zero.symm.trans_lt ((decreasing hM hb hbc hcd) ⟨hm,lt.le⟩ ⟨hM,le_rfl⟩ lt)
  exact zero.symm.trans_lt ((increasing hM hb hbc hcd) (mem_Ici.mpr le_rfl) gt.le gt)

theorem gap_nonneg (hM : 0 < M) (hb : 0 < b) (hbc : b < c) (hcd : c < d)
    (hm : 0 < m) : 0 ≤ gap M b c d m := by
  by_cases h : m = M
  · subst m
    exact le_of_eq (sub_self _).symm
  exact (gap_pos hM hb hbc hcd hm h).le

variable {I : Type*} (s : Finset I) (mass w : I → ℝ) (v o : ℝ)

def readAt (M t : ℝ) :=
  (∑ i ∈ s, w i * exp (-mass i*t)) - v * exp (-M*t) + o

def contrast (M b c d : ℝ) (y : ℝ → ℝ) :=
  (y 0 - y b) - scale M b c d * (y 0 - y c) - base M b c d * (y 0 - y d)

private theorem diff (M t : ℝ) :
    readAt s mass w v o M 0 - readAt s mass w v o M t =
    (∑ i ∈ s, w i * dropAt t (mass i)) - v * dropAt t M := by
  simp only [readAt, dropAt, mul_zero, exp_zero, mul_one, mul_sub, sum_sub_distrib,
    neg_mul, mul_comm t]
  ring

private theorem line (M b c : ℝ) (hd : 0 < d) (hm : 0 < m) :
    dropAt d m * gap M b c d m =
    dropAt b m - scale M b c d * dropAt c m - base M b c d * dropAt d m := by
  unfold gap ratio
  have h := (drop_pos hd hm).ne'
  field_simp

theorem identity (b c : ℝ) (hM : 0 < M) (hd : 0 < d) (hm : ∀ i ∈ s, 0 < mass i) :
    contrast M b c d (readAt s mass w v o M) =
      ∑ i ∈ s, w i * dropAt d (mass i) * gap M b c d (mass i) := by
  have zero : gap M b c d M = 0 := sub_self _
  have h := line M b c hd hM
  rw [zero, mul_zero] at h
  unfold contrast
  rw [diff, diff, diff]
  have e : (∑ i ∈ s, w i * dropAt d (mass i) * gap M b c d (mass i)) =
      ∑ i ∈ s, w i * (dropAt b (mass i) - scale M b c d * dropAt c (mass i) -
        base M b c d * dropAt d (mass i)) := by
    refine sum_congr rfl fun i hi => ?_
    rw [mul_assoc, line M b c hd (hm i hi)]
  rw [e]
  simp only [mul_sub, mul_left_comm (w _) (scale _ _ _ _),
    mul_left_comm (w _) (base _ _ _ _), sum_sub_distrib, ← mul_sum]
  linear_combination v * h

theorem rigidity (hM : 0 < M) (hb : 0 < b) (hbc : b < c) (hcd : c < d)
    (hm : ∀ i ∈ s, 0 < mass i) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hz : contrast M b c d (readAt s mass w v o M) = 0) :
    ∀ i ∈ s, w i = 0 ∨ mass i = M := by
  have hd := hb.trans (hbc.trans hcd)
  rw [identity s mass w v o b c hM hd hm] at hz
  intro i hi
  have e := (sum_eq_zero_iff_of_nonneg (fun j hj =>
    mul_nonneg (mul_nonneg (hw j hj) (drop_pos hd (hm j hj)).le)
      (gap_nonneg hM hb hbc hcd (hm j hj)))).mp hz i hi
  by_contra! ne
  exact (mul_ne_zero (mul_ne_zero ne.1 (drop_pos hd (hm i hi)).ne')
    (gap_pos hM hb hbc hcd (hm i hi) ne.2).ne') e

theorem tail_bound (hM : 0 < M) (hb : 0 < b) (hbc : b < c) (hcd : c < d)
    (hm : ∀ i ∈ s, 0 < mass i) (hw : ∀ i ∈ s, 0 ≤ w i)
    (p : Finset I) (sub : p ⊆ s) (l u z : ℝ) (hl : 0 < l) (low : l ≤ M) (high : M ≤ u)
    (off : ∀ i ∈ p, mass i ≤ l ∨ u ≤ mass i)
    (dl : z ≤ gap M b c d l) (du : z ≤ gap M b c d u) :
    z * (∑ i ∈ p, w i * dropAt d (mass i)) ≤ contrast M b c d (readAt s mass w v o M) := by
  have hd := hb.trans (hbc.trans hcd)
  rw [identity s mass w v o b c hM hd hm, mul_sum]
  refine le_trans (b := ∑ i ∈ p, w i * dropAt d (mass i) * gap M b c d (mass i)) ?_ ?_
  · refine sum_le_sum fun i hi => ?_
    have hmi := hm i (sub hi)
    rw [mul_comm z]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw i (sub hi)) (drop_pos hd hmi).le)
    rcases off i hi with h|h
    · exact dl.trans ((decreasing hM hb hbc hcd).antitoneOn
        ⟨hmi,h.trans low⟩ ⟨hl,low⟩ h)
    exact du.trans ((increasing hM hb hbc hcd).monotoneOn
      (mem_Ici.mpr high) (mem_Ici.mpr (high.trans h)) h)
  exact sum_le_sum_of_subset_of_nonneg sub fun i hi _ =>
    mul_nonneg (mul_nonneg (hw i hi) (drop_pos hd (hm i hi)).le)
      (gap_nonneg hM hb hbc hcd (hm i hi))

def upper (a x e : ℝ) := a*x + |a| * e

private theorem one_bound (a x e y : ℝ) (h : |y-x| ≤ e) : a*y ≤ upper a x e := by
  have h' := (le_abs_self (a*(y-x))).trans
    ((abs_mul a (y-x)).le.trans (mul_le_mul_of_nonneg_left h (abs_nonneg a)))
  unfold upper
  linear_combination h'

def budget (M b c d y₀ y₁ y₂ y₃ e₀ e₁ e₂ e₃ : ℝ) :=
  upper (1-scale M b c d-base M b c d) y₀ e₀ + upper (-1) y₁ e₁ +
  upper (scale M b c d) y₂ e₂ + upper (base M b c d) y₃ e₃

theorem noisy (M b c d y₀ y₁ y₂ y₃ e₀ e₁ e₂ e₃ : ℝ) (y : ℝ → ℝ)
    (h₀ : |y 0-y₀| ≤ e₀) (h₁ : |y b-y₁| ≤ e₁)
    (h₂ : |y c-y₂| ≤ e₂) (h₃ : |y d-y₃| ≤ e₃) :
    contrast M b c d y ≤ budget M b c d y₀ y₁ y₂ y₃ e₀ e₁ e₂ e₃ := by
  unfold contrast budget
  linear_combination one_bound (1-scale M b c d-base M b c d) _ _ _ h₀ +
    one_bound (-1) _ _ _ h₁ + one_bound (scale M b c d) _ _ _ h₂ +
    one_bound (base M b c d) _ _ _ h₃

end Layered

namespace Layered
open Real Finset
variable {I : Type*} (s : Finset I) (mass w : I → ℝ) (v o : ℝ)
variable {M b c d : ℝ}

theorem finite_errors (hM : 0 < M) (hb : 0 < b) (hbc : b < c) (hcd : c < d)
    (hm : ∀ i ∈ s, 0 < mass i) (hw : ∀ i ∈ s, 0 ≤ w i)
    (p : Finset I) (sub : p ⊆ s) (l u : ℝ) (hl : 0 < l) (low : l < M) (high : M < u)
    (off : ∀ i ∈ p, mass i ≤ l ∨ u ≤ mass i)
    (y₀ y₁ y₂ y₃ e₀ e₁ e₂ e₃ : ℝ)
    (h₀ : |readAt s mass w v o M 0-y₀| ≤ e₀)
    (h₁ : |readAt s mass w v o M b-y₁| ≤ e₁)
    (h₂ : |readAt s mass w v o M c-y₂| ≤ e₂)
    (h₃ : |readAt s mass w v o M d-y₃| ≤ e₃) :
    (∑ i ∈ p, w i * dropAt d (mass i)) ≤
      budget M b c d y₀ y₁ y₂ y₃ e₀ e₁ e₂ e₃ / min (gap M b c d l) (gap M b c d u) := by
  have pos := lt_min (gap_pos hM hb hbc hcd hl low.ne)
    (gap_pos hM hb hbc hcd (hM.trans high) high.ne')
  apply (le_div_iff₀ pos).mpr
  rw [mul_comm]
  exact (tail_bound s mass w v o hM hb hbc hcd hm hw p sub l u _ hl low.le high.le off
    (min_le_left _ _) (min_le_right _ _)).trans
      (noisy M b c d _ _ _ _ _ _ _ _ _ h₀ h₁ h₂ h₃)

theorem compatible (hM : 0 < M) (hb : 0 < b) (hbc : b < c) (hcd : c < d)
    (hm : ∀ i ∈ s, 0 < mass i) (hw : ∀ i ∈ s, 0 ≤ w i)
    (y₀ y₁ y₂ y₃ e₀ e₁ e₂ e₃ : ℝ)
    (h₀ : |readAt s mass w v o M 0-y₀| ≤ e₀)
    (h₁ : |readAt s mass w v o M b-y₁| ≤ e₁)
    (h₂ : |readAt s mass w v o M c-y₂| ≤ e₂)
    (h₃ : |readAt s mass w v o M d-y₃| ≤ e₃) :
    0 ≤ budget M b c d y₀ y₁ y₂ y₃ e₀ e₁ e₂ e₃ := by
  refine le_trans ?_ (noisy M b c d _ _ _ _ _ _ _ _ _ h₀ h₁ h₂ h₃)
  have hd := hb.trans (hbc.trans hcd)
  rw [identity s mass w v o b c hM hd hm]
  exact sum_nonneg fun i hi =>
    mul_nonneg (mul_nonneg (hw i hi) (drop_pos hd (hm i hi)).le)
      (gap_nonneg hM hb hbc hcd (hm i hi))

end Layered

/- Small interval calculus for the generated numerical certificates.
   All endpoint comparisons are rational goals discharged in the kernel. -/
namespace Layered
open Real
def Box (x l u : ℝ) := l ≤ x ∧ x ≤ u

namespace Box
variable {x y a b c d l u : ℝ}

theorem exactVal (x : ℝ) : Box x x x := ⟨le_rfl,le_rfl⟩

theorem add (hx : Box x a b) (hy : Box y c d) (hl : l ≤ a+c) (hu : b+d ≤ u) :
    Box (x+y) l u :=
  ⟨hl.trans (add_le_add hx.1 hy.1), (add_le_add hx.2 hy.2).trans hu⟩

theorem sub (hx : Box x a b) (hy : Box y c d) (hl : l ≤ a-d) (hu : b-c ≤ u) :
    Box (x-y) l u :=
  ⟨hl.trans (sub_le_sub hx.1 hy.2), (sub_le_sub hx.2 hy.1).trans hu⟩

theorem mul (hx : Box x a b) (hy : Box y c d) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hl : l ≤ a*c) (hu : b*d ≤ u) : Box (x*y) l u :=
  ⟨hl.trans (mul_le_mul hx.1 hy.1 hc (ha.trans hx.1)),
    (mul_le_mul hx.2 hy.2 (hc.trans hy.1) (ha.trans (hx.1.trans hx.2))).trans hu⟩

theorem div (hx : Box x a b) (hy : Box y c d) (ha : 0 ≤ a) (hc : 0 < c)
    (hl : l ≤ a/d) (hu : b/c ≤ u) : Box (x/y) l u :=
  ⟨hl.trans (div_le_div₀ (ha.trans hx.1) hx.1 (hc.trans_le hy.1) hy.2),
    (div_le_div₀ (ha.trans (hx.1.trans hx.2)) hx.2 hc hy.1).trans hu⟩

theorem times (hx : Box x a b) (y : ℝ)
    (hl : l ≤ a*y ∧ l ≤ b*y) (hu : a*y ≤ u ∧ b*y ≤ u) : Box (x*y) l u := by
  rcases le_total 0 y with h | h
  · exact ⟨hl.1.trans (mul_le_mul_of_nonneg_right hx.1 h),
      (mul_le_mul_of_nonneg_right hx.2 h).trans hu.2⟩
  exact ⟨hl.2.trans (mul_le_mul_of_nonpos_right hx.2 h),
    (mul_le_mul_of_nonpos_right hx.1 h).trans hu.1⟩

theorem absPos (hx : Box x a b) (ha : 0 ≤ a) : Box |x| a b := by
  rwa [abs_of_nonneg (ha.trans hx.1)]

theorem absNeg (hx : Box x a b) (hb : b ≤ 0) (hl : l ≤ -b) (hu : -a ≤ u) :
    Box |x| l u := by
  rw [abs_of_nonpos (hx.2.trans hb)]
  exact ⟨hl.trans (neg_le_neg hx.2), (neg_le_neg hx.1).trans hu⟩

theorem double (hx : Box (exp x) a b) (e : y = x+x) (ha : 0 ≤ a)
    (hl : l ≤ a*a) (hu : b*b ≤ u) : Box (exp y) l u := by
  rw [e, exp_add]
  exact hx.mul hx ha ha hl hu

theorem quotient (hx : Box x a b) (hy : Box y c d) {z f g r : ℝ}
    (hz : Box z f g) (hc : 0 < c) (hf : 0 < f) (hr : 0 ≤ r)
    (h₁ : b ≤ r*c) (h₂ : b ≤ r*f) : x / min y z ≤ r := by
  apply (div_le_iff₀ (lt_min (hc.trans_le hy.1) (hf.trans_le hz.1))).mpr
  rcases le_total y z with h|h
  · rw [min_eq_left h]
    exact hx.2.trans (h₁.trans (mul_le_mul_of_nonneg_left hy.1 hr))
  rw [min_eq_right h]
  exact hx.2.trans (h₂.trans (mul_le_mul_of_nonneg_left hz.1 hr))

theorem negative (hx : Box x a b) (hb : b < 0) : x < 0 := hx.2.trans_lt hb

end Box
end Layered
