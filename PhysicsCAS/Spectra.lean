module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-! Three point-source radii constrain a positive mixture of Yukawa forces.
The masses and radii are dimensionless in common reciprocal units. -/
@[expose] public section
noncomputable section
namespace Spectra
open Real Set Finset

def force (m r : ℝ) := (1+m*r) * exp (-m*r)

/-- Scalar response divided by the vector shape, relative to the first radius. -/
def response (M a t m : ℝ) :=
  ((1+m*t) / (1+m*a)) * exp ((M-m)*(t-a)) * ((1+M*a) / (1+M*t))

def width (M a t : ℝ) := (t-a)*(a+t+M*a*t) / ((1+M*a)*(1+M*t))

def slope (M a t m : ℝ) := (1 - response M a t m) / width M a t

def gap (M a b c m : ℝ) := slope M a b m - slope M a c m

def factor (M a t m : ℝ) :=
  ((a+t+m*a*t) / (a+t+M*a*t)) * exp ((M-m)*(t-a))

variable {M a b c m t : ℝ}

theorem response_eq (hM : 0 ≤ M) (ha : 0 < a) (ht : 0 < t) (hm : 0 ≤ m) :
    response M a t m = (force m t / force M t) / (force m a / force M a) := by
  unfold response force
  rw [show (M-m)*(t-a) = (-m*t - -M*t) - (-m*a - -M*a) by ring,
      exp_sub, exp_sub, exp_sub]
  field_simp

theorem width_pos (hM : 0 ≤ M) (ha : 0 < a) (ht : a < t) : 0 < width M a t := by
  have := ha.trans ht
  unfold width
  exact div_pos (mul_pos (sub_pos.mpr ht) (by positivity)) (by positivity)

private theorem slope_deriv (hM : 0 ≤ M) (ha : 0 < a) (ht : a < t) (hm : 0 ≤ m) :
    HasDerivAt (slope M a t)
      (m * ((1+M*a)/(1+m*a))^2 * factor M a t m) m := by
  have ht' := ha.trans ht
  have dt := sub_pos.mpr ht
  have hx : 1 + m*a ≠ 0 := by positivity
  have lin (u : ℝ) : HasDerivAt (fun x : ℝ => 1 + x*u) (1*u) m :=
    ((hasDerivAt_id' m).mul_const u).const_add 1
  have he := (((hasDerivAt_id' m).const_sub M).mul_const (t-a)).exp
  have hd := (((((lin t).div (lin a) hx).mul he).mul_const
    ((1+M*a)/(1+M*t))).const_sub 1).div_const (width M a t)
  convert hd using 1
  · rfl
  unfold factor width
  simp only [Pi.div_apply]
  field_simp
  ring

theorem gap_deriv (hM : 0 ≤ M) (ha : 0 < a) (hab : a < b) (hbc : b < c) (hm : 0 ≤ m) :
    HasDerivAt (gap M a b c)
      (m * ((1+M*a)/(1+m*a))^2 * (factor M a b m - factor M a c m)) m := by
  rw [mul_sub]
  exact (slope_deriv hM ha hab hm).sub (slope_deriv hM ha (hab.trans hbc) hm)

private theorem factor_order (hM : 0 ≤ M) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hm : 0 ≤ m) (h : 0 < (m-M)*(c-b)) : factor M a c m < factor M a b m := by
  have haux : 0 < (a+b+m*a*b)*(a+c+M*a*c)-a^2 := by
    rw [show (a+b+m*a*b)*(a+c+M*a*c)-a^2 =
      a*(c+M*a*c) + (b+m*a*b)*(a+c+M*a*c) by ring]
    positivity
  have step : (a+c+m*a*c)/(a+c+M*a*c) <
      (a+b+m*a*b)/(a+b+M*a*b) * ((m-M)*(c-b)+1) := by
    field_simp
    linarith only [mul_pos h haux]
  unfold factor
  rw [show (M-m)*(b-a) = (m-M)*(c-b)+(M-m)*(c-a) by ring, exp_add, ← mul_assoc]
  exact mul_lt_mul_of_pos_right (step.trans_le
    (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by positivity))) (exp_pos _)

theorem decreasing (hM : 0 ≤ M) (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    StrictAntiOn (gap M a b c) (Icc 0 M) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · exact fun _ h => (gap_deriv hM ha hab hbc h.1).continuousAt.continuousWithinAt
  rw [interior_Icc]
  intro m h
  rw [(gap_deriv hM ha hab hbc h.1.le).deriv]
  have hm := h.1
  apply mul_neg_of_pos_of_neg (by positivity)
  exact sub_neg.mpr (factor_order hM ha (ha.trans (hab.trans hbc)) (ha.trans hab) hm.le
    (mul_pos_of_neg_of_neg (sub_neg.mpr h.2) (sub_neg.mpr hbc)))

theorem increasing (hM : 0 ≤ M) (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    StrictMonoOn (gap M a b c) (Ici M) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact fun _ h => (gap_deriv hM ha hab hbc (hM.trans h)).continuousAt.continuousWithinAt
  rw [interior_Ici]
  intro m h
  have hm : 0 < m := hM.trans_lt h
  rw [(gap_deriv hM ha hab hbc hm.le).deriv]
  exact mul_pos (by positivity) (sub_pos.mpr (factor_order hM ha (ha.trans hab)
    (ha.trans (hab.trans hbc)) hm.le (mul_pos (sub_pos.mpr h) (sub_pos.mpr hbc))))

theorem gap_self (hM : 0 ≤ M) (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    gap M a b c M = 0 := by
  have hb := ha.trans hab
  have hc := hb.trans hbc
  have eq (t : ℝ) (ht : 0 < t) : response M a t M = 1 := by
    simp only [response, sub_self, zero_mul, exp_zero, mul_one]
    field_simp
  simp [gap, slope, eq b hb, eq c hc]

theorem outside (hM : 0 ≤ M) (ha : 0 < a) (hab : a < b) (hbc : b < c) (hm : 0 ≤ m)
    (hne : m ≠ M) : 0 < gap M a b c m := by
  rw [← gap_self hM ha hab hbc]
  rcases lt_or_gt_of_ne hne with h | h
  · exact decreasing hM ha hab hbc ⟨hm,h.le⟩ ⟨hM,le_rfl⟩ h
  · exact increasing hM ha hab hbc (mem_Ici.mpr le_rfl) (mem_Ici.mpr h.le) h


theorem gap_nonneg (hM : 0 ≤ M) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hm : 0 ≤ m) : 0 ≤ gap M a b c m := by
  by_cases h : m = M
  · rw [h, gap_self hM ha hab hbc]
  · exact (outside hM ha hab hbc hm h).le

variable {I : Type} (modes : Finset I) (mass w : I → ℝ) (v : ℝ)

def reading (M a t : ℝ) :=
  (∑ i ∈ modes, w i * response M a t (mass i)) - v

theorem anchor (hM : 0 ≤ M) (ha : 0 < a) (hm : ∀ i ∈ modes, 0 ≤ mass i) :
    reading modes mass w v M a a = (∑ i ∈ modes, w i) - v := by
  unfold reading
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have := hm i hi
  simp only [response, sub_self, mul_zero, exp_zero, mul_one]
  field_simp

theorem contrast (hM : 0 ≤ M) (ha : 0 < a) (hm : ∀ i ∈ modes, 0 ≤ mass i) :
    (∑ i ∈ modes, w i * gap M a b c (mass i)) =
    (reading modes mass w v M a a - reading modes mass w v M a b) / width M a b -
    (reading modes mass w v M a a - reading modes mass w v M a c) / width M a c := by
  rw [anchor modes mass w v hM ha hm]
  simp only [gap, slope, mul_sub, mul_div_assoc', mul_one, sum_sub_distrib,
    reading, sub_sub_sub_cancel_right]
  simp only [div_eq_mul_inv, ← sum_mul, sum_sub_distrib]

/-- Three zero residuals force every active scalar to have the vector mass. -/
theorem rigidity (hM : 0 ≤ M) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hm : ∀ i ∈ modes, 0 ≤ mass i) (hw : ∀ i ∈ modes, 0 ≤ w i)
    (h1 : reading modes mass w v M a a = 0) (h2 : reading modes mass w v M a b = 0)
    (h3 : reading modes mass w v M a c = 0) :
    (∑ i ∈ modes, w i) = v ∧ ∀ i ∈ modes, w i = 0 ∨ mass i = M := by
  have hz := contrast (b:=b) (c:=c) modes mass w v hM ha hm
  rw [h1,h2,h3] at hz
  simp only [sub_self,zero_div] at hz
  rw [anchor modes mass w v hM ha hm] at h1
  refine ⟨sub_eq_zero.mp h1, fun i hi => ?_⟩
  have zero := (sum_eq_zero_iff_of_nonneg (fun j hj =>
    mul_nonneg (hw j hj) (gap_nonneg hM ha hab hbc (hm j hj)))).mp hz i hi
  rcases mul_eq_zero.mp zero with h|h
  · exact Or.inl h
  · exact Or.inr (by_contra fun hn => (outside hM ha hab hbc (hm i hi) hn).ne' h)

theorem all_radii (hM : 0 ≤ M) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hm : ∀ i ∈ modes, 0 ≤ mass i) (hw : ∀ i ∈ modes, 0 ≤ w i)
    (h1 : reading modes mass w v M a a = 0) (h2 : reading modes mass w v M a b = 0)
    (h3 : reading modes mass w v M a c = 0) (ht : 0 < t) :
    reading modes mass w v M a t = 0 := by
  obtain ⟨total, eq⟩ := rigidity modes mass w v hM ha hab hbc hm hw h1 h2 h3
  apply sub_eq_zero.mpr
  rw [← total]
  refine sum_congr rfl fun i hi => ?_
  rcases eq i hi with h|h
  · simp [h]
  · rw [h]
    simp only [response, sub_self, zero_mul, exp_zero, mul_one]
    field_simp

/-- With finite errors the weight at the near radius is bounded away from
    a prescribed mass window, even if the number of modes is unknown. -/
theorem tail_bound (hM : 0 ≤ M) (ha : 0 < a) (hab : a < b) (hbc : b < c)
    (hm : ∀ i ∈ modes, 0 ≤ mass i) (hw : ∀ i ∈ modes, 0 ≤ w i)
    (part : Finset I) (subset : part ⊆ modes) (l u d : ℝ)
    (low : l ≤ M) (high : M ≤ u)
    (off : ∀ i ∈ part, mass i ≤ l ∨ u ≤ mass i)
    (dl : d ≤ gap M a b c l) (du : d ≤ gap M a b c u) :
    d * (∑ i ∈ part, w i) ≤
    (reading modes mass w v M a a - reading modes mass w v M a b) / width M a b -
    (reading modes mass w v M a a - reading modes mass w v M a c) / width M a c := by
  rw [← contrast modes mass w v hM ha hm, mul_sum]
  refine le_trans (b := ∑ i ∈ part, w i * gap M a b c (mass i)) ?_ ?_
  · refine sum_le_sum fun i hi => ?_
    have hmi := hm i (subset hi)
    rw [mul_comm d]
    apply mul_le_mul_of_nonneg_left _ (hw i (subset hi))
    rcases off i hi with h|h
    · exact dl.trans ((decreasing hM ha hab hbc).antitoneOn
        ⟨hmi,h.trans low⟩ ⟨hmi.trans h,low⟩ h)
    · exact du.trans ((increasing hM ha hab hbc).monotoneOn
        (mem_Ici.mpr high) (mem_Ici.mpr (high.trans h)) h)
  · exact sum_le_sum_of_subset_of_nonneg subset fun i hi _ =>
      mul_nonneg (hw i hi) (gap_nonneg hM ha hab hbc (hm i hi))


private theorem slope_mono (hM : 0 ≤ M) (ha : 0 < a) (hab : a < b) :
    StrictMonoOn (slope M a b) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _)
  · exact fun _ h => (slope_deriv hM ha hab h).continuousAt.continuousWithinAt
  rw [interior_Ici]
  intro m h
  have hm : 0 < m := h
  have hb := ha.trans hab
  rw [(slope_deriv hM ha hab hm.le).deriv]
  unfold factor
  positivity

/-- Two distances always admit an imitation with two different scalar masses,
    one below and one above a strictly positive vector mass. -/
theorem two_radii {l u : ℝ} (hl : 0 ≤ l) (hlM : l < M) (hMu : M < u)
    (ha : 0 < a) (hab : a < b) :
    ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x+y = 1 ∧
      x * response M a b l + y * response M a b u = 1 := by
  have hM := hl.trans hlM.le
  have w := width_pos hM ha hab
  have hb := ha.trans hab
  have mid : slope M a b M = 0 := by
    have hh : response M a b M = 1 := by
      simp only [response, sub_self, zero_mul, exp_zero, mul_one]
      field_simp
    simp [slope, hh]
  have left := slope_mono hM ha hab (mem_Ici.mpr hl) (mem_Ici.mpr hM) hlM
  have right := slope_mono hM ha hab (mem_Ici.mpr hM) (mem_Ici.mpr (hM.trans hMu.le)) hMu
  rw [mid, slope, div_lt_iff₀ w, zero_mul, sub_neg] at left
  rw [mid, slope, lt_div_iff₀ w, zero_mul, sub_pos] at right
  have diff := sub_pos.mpr (right.trans left)
  refine ⟨(1-response M a b u)/(response M a b l-response M a b u),
          (response M a b l-1)/(response M a b l-response M a b u),
          div_pos (sub_pos.mpr right) diff, div_pos (sub_pos.mpr left) diff, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    ring


/-- With an arbitrary inverse-square offset, work with raw residues instead
    of the weights at the anchor radius. -/
def raw (offset M r : ℝ) :=
  (∑ i ∈ modes, w i * force (mass i) r) - v * force M r + offset

private def moment (M r : ℝ) :=
  (∑ i ∈ modes, w i * mass i ^ 2 * exp ((M - mass i) * r)) - v * M^2

private def curvature (M r : ℝ) :=
  ∑ i ∈ modes, w i * mass i ^ 2 * (M - mass i)^2 * exp ((M - mass i) * r)

private def tangent (M r : ℝ) :=
  ∑ i ∈ modes, w i * mass i ^ 2 * (M - mass i) * exp ((M - mass i) * r)

theorem force_deriv (x r : ℝ) :
    HasDerivAt (force x) (-r * x^2 * exp (-x*r)) r := by
  convert (((hasDerivAt_id' r).const_mul x).const_add 1).mul
    ((hasDerivAt_id' r).const_mul (-x)).exp using 1
  · rfl
  ring

private theorem raw_deriv (offset M r : ℝ) :
    HasDerivAt (raw modes mass w v offset M)
      ((-r * exp (-M*r)) * moment modes mass w v M r) r := by
  have hs := HasDerivAt.fun_sum (u:=modes) (fun i _ => (force_deriv (mass i) r).const_mul (w i))
  convert (hs.sub ((force_deriv M r).const_mul v)).add_const offset using 1
  · rfl
  unfold moment
  rw [mul_sub,mul_sum]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [show (M - mass i)*r = -mass i*r - -M*r by ring, exp_sub]
    field_simp
  · ring

private theorem moment_deriv (M r : ℝ) :
    HasDerivAt (moment modes mass w v M) (tangent modes mass w M r) r := by
  have hs := HasDerivAt.fun_sum (u:=modes) (fun i _ =>
    (((hasDerivAt_id' r).const_mul (M-mass i)).exp).const_mul (w i * mass i^2))
  convert hs.sub_const (v*M^2) using 1
  · rfl
  refine sum_congr rfl fun i _ => ?_
  ring

private theorem tangent_deriv (M r : ℝ) :
    HasDerivAt (tangent modes mass w M) (curvature modes mass w M r) r := by
  convert HasDerivAt.fun_sum (u:=modes) (fun i _ =>
    (((hasDerivAt_id' r).const_mul (M-mass i)).exp).const_mul
      (w i * mass i^2 * (M-mass i))) using 1
  · rfl
  refine sum_congr rfl fun i _ => ?_
  ring

private theorem between {f g : ℝ → ℝ} {x y : ℝ} (h : ∀ r, HasDerivAt f (g r) r)
    (lt : x < y) (h1 : f x = 0) (h2 : f y = 0) : ∃ t ∈ Ioo x y, g t = 0 :=
  exists_hasDerivAt_eq_zero lt (fun r _ => (h r).continuousAt.continuousWithinAt)
    (h1.trans h2.symm) (fun r _ => h r)

private theorem critical {offset : ℝ} (ha : 0 < a) (hab : a < b)
    (h1 : raw modes mass w v offset M a = 0) (h2 : raw modes mass w v offset M b = 0) :
    ∃ r ∈ Ioo a b, moment modes mass w v M r = 0 := by
  obtain ⟨r,h,hr⟩ := between (raw_deriv modes mass w v offset M) hab h1 h2
  exact ⟨r,h,(mul_eq_zero.mp hr).resolve_left
    (mul_ne_zero (neg_ne_zero.mpr (ha.trans h.1).ne') (exp_pos _).ne')⟩

/-- Four distances with the same unknown offset. A massless component
    may remain, since its raw shape is a constant. -/
theorem four_radii {offset d : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hw : ∀ i ∈ modes, 0 ≤ w i)
    (h1 : raw modes mass w v offset M a = 0) (h2 : raw modes mass w v offset M b = 0)
    (h3 : raw modes mass w v offset M c = 0) (h4 : raw modes mass w v offset M d = 0) :
    ∀ i ∈ modes, w i = 0 ∨ mass i = 0 ∨ mass i = M := by
  obtain ⟨x,hx,zx⟩ := critical modes mass w v ha hab h1 h2
  obtain ⟨y,hy,zy⟩ := critical modes mass w v (ha.trans hab) hbc h2 h3
  obtain ⟨z,hz,zz⟩ := critical modes mass w v ((ha.trans hab).trans hbc) hcd h3 h4
  obtain ⟨u,hu,zu⟩ := between (moment_deriv modes mass w v M) (hx.2.trans hy.1) zx zy
  obtain ⟨t,ht,zt⟩ := between (moment_deriv modes mass w v M) (hy.2.trans hz.1) zy zz
  obtain ⟨r,_,zero⟩ := between (tangent_deriv modes mass w M) (hu.2.trans ht.1) zu zt
  unfold curvature at zero
  intro i hi
  have term := (sum_eq_zero_iff_of_nonneg
    (fun j hj => mul_nonneg (mul_nonneg (mul_nonneg (hw j hj) (sq_nonneg (mass j)))
      (sq_nonneg (M-mass j))) (exp_pos ((M-mass j)*r)).le)).mp zero i hi
  by_contra! nonzero
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero nonzero.1 (pow_ne_zero _ nonzero.2.1))
    (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm nonzero.2.2)))) (exp_pos _).ne') term

end Spectra
