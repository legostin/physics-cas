module

public import PhysicsCAS.Twins
public import PhysicsCAS.SortedMoments
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Linear variations of rectangular tori, dimension bounds, and Newton inversion. -/
@[expose] public section
noncomputable section
namespace DeformLaw
open Real Finset
set_option maxHeartbeats 2400000

section Inverse
variable {σ R : Type*} [Fintype σ] [CommRing R] [IsDomain R] [Algebra ℝ R]

/-- Applies to numbers and also to a polynomial ring of probe directions. -/
theorem roots (v w : σ → R)
    (h : ∀ i, 1 ≤ i → i ≤ Fintype.card σ → ∑ j, v j ^ i = ∑ j, w j ^ i) :
    univ.val.map v = univ.val.map w := by
  have hm : ∀ i, 1 ≤ i → i ≤ Fintype.card σ →
      MvPolynomial.aeval v (MvPolynomial.psum σ ℝ i) =
        MvPolynomial.aeval w (MvPolynomial.psum σ ℝ i) := by
    simpa [MvPolynomial.psum] using h
  have he (k : ℕ) (hk : k ≤ Fintype.card σ) :
      (univ.val.map v).esymm k = (univ.val.map w).esymm k := by
    rw [← MvPolynomial.aeval_esymm_eq_multiset_esymm σ ℝ,
        ← MvPolynomial.aeval_esymm_eq_multiset_esymm σ ℝ]
    exact RadiativeLaw.elementary _ _ hm k hk
  have hh : ((univ.val.map v).map (fun t => Polynomial.X - Polynomial.C t)).prod =
      ((univ.val.map w).map (fun t => Polynomial.X - Polynomial.C t)).prod := by
    rw [Multiset.prod_X_sub_X_eq_sum_esymm,Multiset.prod_X_sub_X_eq_sum_esymm]
    simp only [Multiset.card_map, Finset.card_val, card_univ]
    apply sum_congr rfl
    intro k hk
    rw [he k (Nat.le_of_lt_succ (mem_range.mp hk))]
  simpa only [Polynomial.roots_multiset_prod_X_sub_C] using congrArg Polynomial.roots hh

/-- Comparison of the response through degree n recovers the entire multiset.
The input property is triangularity with nonzero diagonal in the power sums. -/
theorem recover (v w : σ → R) (J : (σ → R) → ℕ → R)
    (tri : ∀ i, 1 ≤ i → i ≤ Fintype.card σ →
      (∀ k, 1 ≤ k → k < i → ∑ j, v j ^ k = ∑ j, w j ^ k) →
      ∃ c : R, c ≠ 0 ∧ J v i - J w i = c * ((∑ j, v j ^ i) - ∑ j, w j ^ i))
    (eq : ∀ i, 1 ≤ i → i ≤ Fintype.card σ → J v i = J w i) :
    univ.val.map v = univ.val.map w := by
  apply roots
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi hn
    obtain ⟨c,hc,h⟩ := tri i hi hn (fun k hk lt => ih k lt hk (by omega))
    rw [eq i hi hn,sub_self, eq_comm,mul_eq_zero,or_iff_right hc,sub_eq_zero] at h
    exact h

end Inverse

section Gram
variable {ι σ : Type*} [Fintype ι] [Fintype σ]
def sample (w : σ → ℝ) (a : σ → ι → ℝ) (k : ℕ) (x : ι → ℝ) : ℝ :=
  ∑ i, w i * (∑ j, a i j * x j)^k
def moment (w : σ → ℝ) (a : σ → ι → ℝ) {k : ℕ} (p : Fin k → ι) : ℝ :=
  ∑ i, w i * ∏ j, a i (p j)

theorem expansion (w : σ → ℝ) (a : σ → ι → ℝ) (k : ℕ) (x : ι → ℝ) :
    sample w a k x = ∑ p : Fin k → ι, moment w a p * ∏ j, x (p j) := by
  unfold sample moment
  simp_rw [Fintype.sum_pow, prod_mul_distrib,mul_sum,sum_mul, ←mul_assoc]
  rw [sum_comm]

/-- Use only the input vectors as probes. No enumeration of all mixed monomials. -/
theorem gram (w : σ → ℝ) (a : σ → ι → ℝ) (k : ℕ) :
    ∑ i, w i * sample w a k (a i) =
      ∑ p : Fin k → ι, (moment w a p)^2 := by
  simp_rw [expansion, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sq]
  conv_rhs =>
    enter [2]
    unfold moment
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  ring

theorem probes (w : σ → ℝ) (a : σ → ι → ℝ) (k : ℕ) :
    (∑ i, w i * sample w a k (a i)) = 0 ↔ ∀ x, sample w a k x = 0 := by
  constructor
  · intro h x
    rw [gram] at h
    have zero (p : Fin k → ι) : moment w a p = 0 := by
      have hh := single_le_sum (f := fun q : Fin k → ι => (moment w a q)^2)
        (fun q _ => sq_nonneg _) (mem_univ p)
      rw [h] at hh
      nlinarith
    rw [expansion]
    simp [zero]
  · intro h
    simp [h]
end Gram

/-- Evaluating on each m-th root once annihilates every lower positive
power sum and returns m at degree m. Other coordinates can be set to zero. -/
theorem mask {m k : ℕ} {w : ℂ} (h : IsPrimitiveRoot w m)
    (hp : 0 < k) (hk : k ≤ m) :
    ∑ j ∈ range m, (w^j)^k = if k = m then (m : ℂ) else 0 := by
  have swap (j : ℕ) : (w^j)^k = (w^k)^j := by rw [←pow_mul,mul_comm,pow_mul]
  simp_rw [swap]
  split_ifs with eq
  · simp [eq,h.pow_eq_one]
  have hh : w^k ≠ 1 := by
    rw [Ne,h.pow_eq_one_iff_dvd]
    exact fun e => eq (le_antisymm hk (Nat.le_of_dvd hp e))
  apply (mul_eq_zero.mp (show (∑ j ∈ range m,(w^k)^j) * (w^k - 1) = 0 from ?_)).resolve_right
    (sub_ne_zero.mpr hh)
  rw [geom_sum_mul,←pow_mul,mul_comm,pow_mul,h.pow_eq_one,one_pow,sub_self]

/-- Arithmetic form of the sign test, inclusive of the induction range. -/
theorem primitive {u v e : ℝ} (hu : |u| ≤ 1/8) (hv : |v| ≤ 1/50)
    (he : |e| ≤ 3/4) : 1/16 ≤ 1 + u + v + e ∧ 1 + u + v + e ≤ 31/16 := by
  rw [abs_le] at hu hv he
  constructor <;> linarith

theorem leading {e : ℝ} (he : |e| ≤ 15/16) : 1/16 ≤ 1 + e ∧ 1 + e ≤ 31/16 := by
  rw [abs_le] at he
  constructor <;> linarith

/-- The half unit disc maps into a right half-plane, with a sharp real bound. -/
theorem disk {z : ℂ} {r : ℝ} (h : ‖z‖ ≤ r) (hr : r ≤ 1/2) :
    exp (-2*r) ≤ (Complex.exp (2*z)).re := by
  have hx : 0 ≤ r + z.re := by
    linarith [neg_le_abs z.re, Complex.abs_re_le_norm z]
  have hq := pow_le_pow_left₀ (norm_nonneg z) h 2
  rw [Complex.sq_norm, Complex.normSq_apply] at hq
  have ha : 0 ≤ 2*(r+z.re) := by positivity
  have l := quadratic_le_exp_of_nonneg ha
  have c : 1 - 2*(r+z.re) + (2*(r+z.re))^2/2 ≤ cos (2*z.im) := by
    apply le_trans _ one_sub_sq_div_two_le_cos
    nlinarith [mul_nonneg (show 0 ≤ 1-2*r by linarith) hx]
  have hc : 0 ≤ cos (2*z.im) := by nlinarith [sq_nonneg (2*(r+z.re)-1)]
  rw [Complex.exp_re]
  norm_num [Complex.mul_re,Complex.mul_im]
  apply le_of_mul_le_mul_left _ (exp_pos (2*r))
  rw [← exp_add, add_neg_cancel, exp_zero, ← mul_assoc, ← exp_add,
      show 2*r + 2*z.re = 2*(r+z.re) by ring]
  apply le_trans _ (mul_le_mul_of_nonneg_right l hc)
  apply le_trans _ (mul_le_mul_of_nonneg_left c (by positivity))
  nlinarith [show 0 ≤ (2*(r+z.re))^4 by positivity]

section Rays
open Metric
variable {σ : Type*} [Fintype σ]

def lattice (a : σ → ℝ) (v : σ → ℂ) (z : ℂ) : ℂ :=
  ∑ i, (a i : ℂ) * Complex.exp (2*(z*v i))

theorem real_part {a : σ → ℝ} {v : σ → ℂ} {z : ℂ} {r : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hv : ∀ i, ‖v i‖ ≤ 1)
    (h : ‖z‖ ≤ r) (hr : r ≤ 1/2) :
    (∑ i, a i) * exp (-2*r) ≤ (lattice a v z).re := by
  rw [lattice,Complex.re_sum, Finset.sum_mul]
  apply sum_le_sum
  intro i _
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  apply mul_le_mul_of_nonneg_left _ (ha i)
  apply disk _ hr
  rw [norm_mul]
  simpa using mul_le_mul h (hv i) (norm_nonneg _) ((norm_nonneg _).trans h)

/-- The Cauchy estimate for a single nonzero vector. Use either roots of unity
or real velocities for v and squared integer coordinates for a. -/
theorem cauchy {a : σ → ℝ} {v : σ → ℂ} {r s : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hn : 0 < ∑ i, a i)
    (hv : ∀ i, ‖v i‖ ≤ 1) (hp : 0 < r) (hr : r ≤ 1/2) (hs : 0 ≤ s) (m : ℕ) :
    ‖iteratedDeriv m (fun z => lattice a v z ^ ((-s:ℝ):ℂ)) (0:ℂ)‖ ≤
    m.factorial * ((∑ i, a i) ^ (-s) * exp (2*s*r)) / r^m := by
  have pos : 0 < (∑ i, a i) * exp (-2*r) := by positivity
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hp
  · apply DifferentiableOn.diffContOnCl
    intro z hz
    have h : ‖z‖ ≤ r := by
      simpa using (closure_ball_subset_closedBall hz : z ∈ closedBall (0:ℂ) r)
    have diff : DifferentiableAt ℂ (lattice a v) z := by
      unfold lattice
      fun_prop
    exact (diff.cpow_const (Complex.mem_slitPlane_iff.mpr
      (.inl (pos.trans_le (real_part ha hv h hr))))).differentiableWithinAt
  · intro z hz
    have h : ‖z‖ ≤ r := (show ‖z‖ = r by simpa using hz).le
    rw [Complex.norm_cpow_real]
    have hle := (real_part ha hv h hr).trans (Complex.re_le_norm _)
    apply le_trans (Real.rpow_le_rpow_of_nonpos pos hle (neg_nonpos.mpr hs))
    rw [Real.mul_rpow hn.le (exp_pos _).le, ← Real.exp_mul,
      show -2*r * -s = 2*s*r by ring]

end Rays

/- Endpoint bounds for the Cauchy radius. -/
def beta (m : ℕ) (x : ℝ) : ℝ := exp x * ((m-1).factorial:ℝ) / (2*x^m)
def wall (n : ℕ) : ℝ := max (beta 2 2) (beta n (((n:ℝ)+4)/2))

theorem shrink {x : ℝ} (h1 : x ≤ 1) (m : ℕ) :
    (1-x)^m ≤ exp (-(m:ℝ)*x) := by
  rw [neg_mul,←mul_neg,exp_natCast_mul]
  apply pow_le_pow_left₀ (sub_nonneg.mpr h1)
  linarith [Real.add_one_le_exp (-x)]

theorem up (m : ℕ) (hm : 0<m) :
    beta (m+1) (m+1) ≤ beta m m := by
  have p : (0:ℝ)<m := by positivity
  have z := shrink (x:=1/((m:ℝ)+1))
    (by rw [div_le_iff₀ (by positivity)]; linarith) (m+1)
  rw [Nat.cast_add_one,show -((m:ℝ)+1)*(1/(m+1)) = -1 by field_simp,
      show (1:ℝ) - 1/(m+1) = m/(m+1) by field_simp;ring,div_pow,Real.exp_neg,
      ← one_div] at z
  have h : exp 1 * (m:ℝ)^(m+1) ≤ ((m:ℝ)+1)^(m+1) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at z
    linarith
  have fac : m.factorial = m*(m-1).factorial := by
    simpa [Nat.sub_add_cancel hm] using (Nat.factorial_succ (m-1))
  unfold beta
  rw [Nat.add_sub_cancel,fac,Nat.cast_mul,exp_add,div_le_div_iff₀ (by positivity) (by positivity)]
  have ht := mul_le_mul_of_nonneg_left h
    (show 0 ≤ 2*exp m*((m-1).factorial:ℝ) by positivity)
  rw [pow_succ (m:ℝ)] at ht
  linarith

theorem down {x : ℝ} (hp : 0<x) (m : ℕ) (hm : x ≤ m) :
    beta m x ≤ beta (m+1) x := by
  have hh : 0 < m := by exact_mod_cast (hp.trans_le hm)
  have fac : m.factorial = m*(m-1).factorial := by
    simpa [Nat.sub_add_cancel hh] using (Nat.factorial_succ (m-1))
  unfold beta
  rw [Nat.add_sub_cancel,fac,Nat.cast_mul,pow_succ,div_le_div_iff₀
    (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hm
    (show 0 ≤ 2*exp x*((m-1).factorial:ℝ)*x^m by positivity)]

theorem endpoints {m n : ℕ} (hm : 2 ≤ m) (hn : m ≤ n) :
    beta m (min (m:ℝ) (((n:ℝ)+4)/2)) ≤ wall n := by
  unfold wall
  rcases le_total (m:ℝ) (((n:ℝ)+4)/2) with h|h
  · rw [min_eq_left h]
    apply le_trans _ (le_max_left _ _)
    clear hn h
    induction m,hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      rw [Nat.cast_add_one]
      exact le_trans (up m (by omega)) ih
  · rw [min_eq_right h]
    apply le_trans _ (le_max_right _ _)
    have hp : 0 < ((n:ℝ)+4)/2 := by positivity
    generalize ((n:ℝ)+4)/2 = s at hp h ⊢
    induction n,hn using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      apply ih.trans (down hp _ _)
      exact le_trans h (by exact_mod_cast hj)

theorem step_exp {z : ℝ} :
    2*exp (1/2)*z*exp (-z) ≤ 61/50 := by
  have he : 2 ≤ 61/50*exp (1/2) := by
    rw [exp_half]
    have low : (100/61:ℝ) ≤ √(exp 1) := by
      rw [Real.le_sqrt (by norm_num) (exp_pos _).le]
      linarith [exp_one_gt_d9]
    linarith
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (z-1)) (exp_pos (-z)).le
  rw [← exp_add,show z-1 + -z = -1 by ring,exp_neg 1,sub_add_cancel] at h
  calc
    _ ≤ 2*exp (1/2)*(exp 1)⁻¹ := by
      rw [mul_assoc (2*exp _)]
      exact mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ 61/50 := by
      rw [← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
      have t := mul_le_mul_of_nonneg_right he (exp_pos (1/2)).le
      rw [mul_assoc,←exp_add,show 1/2+1/2 = (1:ℝ) by norm_num] at t
      exact t

theorem wall_step {n : ℕ} (hn : 0<n) : wall (n+1) ≤ 61/50*wall n := by
  have hp : (0:ℝ)<n := by positivity
  let X := ((n:ℝ)+4)/2
  let Y := ((n:ℝ)+5)/2
  have x : 0<X := by unfold X;positivity
  have y : 0<Y := by unfold Y;positivity
  have g : (X/Y)^n ≤ exp (-((n:ℝ)/(n+5))) := by
    have hh := shrink (x:=1/((n:ℝ)+5))
      (by rw [div_le_iff₀ (by positivity)]; linarith) n
    rw [show 1 - 1/((n:ℝ)+5) = X/Y by unfold X Y; field_simp; ring,
      show -(n:ℝ)*(1/(n+5)) = -(n/(n+5)) by ring] at hh
    exact hh
  have est : exp (1/2)*(n:ℝ)/Y * (X/Y)^n ≤ 61/50 := by
    apply le_trans (mul_le_mul_of_nonneg_left g (by positivity))
    rw [show exp (1/2)*(n:ℝ)/Y = 2*exp (1/2)*(n/(n+5)) by unfold Y;field_simp]
    exact step_exp
  have fac : n.factorial = n*(n-1).factorial := by
    simpa [Nat.sub_add_cancel hn] using (Nat.factorial_succ (n-1))
  unfold wall
  rw [Nat.cast_add_one,show ((n:ℝ)+1+4)/2 = Y by unfold Y;ring]
  apply max_le
  · apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num : (0:ℝ) ≤ 61/50))
    unfold beta
    nlinarith [show 0 < exp 2 * (((2-1:ℕ).factorial):ℝ) / (2 * 2^2) by positivity]
  · apply le_trans _ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num : (0:ℝ) ≤ 61/50))
    have eq : exp Y = exp X * exp (1/2) := by
      rw [←exp_add];congr 1; unfold X Y;ring
    change beta (n+1) Y ≤ 61/50*beta n X
    unfold beta
    rw [eq,Nat.add_sub_cancel,fac,Nat.cast_mul,pow_succ]
    rw [div_pow] at est
    field_simp at est ⊢
    nlinarith [mul_le_mul_of_nonneg_left est
      (show 0 ≤ exp X*((n-1).factorial:ℝ) by positivity)]

/-- Counting marked zero coordinates: each vector has at least N-u of them.
An upper bound per fixed mark suffices; there is no inclusion-exclusion. -/
theorem count_zeros {ι σ : Type*} [Fintype ι] [Fintype σ]
    (a : ι → σ → ℕ) (u b : ℕ) (norm : ∀ i, ∑ j, a i j ^ 2 = u)
    (erase : ∀ j, (∑ i, if a i j = 0 then 1 else (0:ℕ)) ≤ b) :
    (Fintype.card σ - u) * Fintype.card ι ≤ Fintype.card σ * b := by
  have h (i : ι) : Fintype.card σ - u ≤ ∑ j, if a i j = 0 then 1 else (0:ℕ) := by
    have hh : ∑ _j : σ, 1 ≤ ∑ j, ((if a i j = 0 then 1 else 0) + a i j ^ 2) := by
      apply sum_le_sum
      intro j _
      split_ifs with h
      · omega
      · exact Nat.le_add_left_of_le (Nat.one_le_pow _ _ (by omega))
    rw [sum_add_distrib,norm] at hh
    simpa using Nat.sub_le_iff_le_add.mpr hh
  have hh := sum_le_sum (s:=univ) (fun i _ => h i)
  rw [sum_comm (f := fun i j => if a i j = 0 then 1 else (0:ℕ))] at hh
  have tt := hh.trans (sum_le_sum (s:=univ) (fun j _ => erase j))
  simpa [mul_comm] using tt

theorem short_ratio {n u : ℝ} (hn : 25 ≤ n) (hu : 2 ≤ u) (h : 2*u ≤ n) :
    n ≤ 77/100*(n-u)*√u := by
  have hn' : 0≤n-u := by linarith
  have hs : 2*(n-2)^2 ≤ (n-u)^2*u := by
    by_cases lt : u ≤ 8
    · have a : 0 ≤ n^2-2*n*(u+2)+u^2+2*u+4 := by
        nlinarith [mul_nonneg (show 0 ≤ n by linarith) (show 0 ≤ n-2*(u+2) by linarith)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) a]
    · have a : n^2 ≤ 4*(n-u)^2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right (le_of_not_ge lt) (sq_nonneg (n-u))]
  have ht : n^2 ≤ (77/100*(n-u)*√u)^2 := by
    rw [mul_pow, sq_sqrt (by linarith),mul_pow]
    nlinarith [sq_nonneg (n-25)]
  exact le_of_sq_le_sq ht (by positivity)

theorem shell_step {n u a b : ℝ} (hn : 25 ≤ n) (hu : 2 ≤ u) (h : 2*u ≤ n)
    (hb : 0≤b) (hz : (n-u)*a ≤ n*b) : a ≤ 77/100*b*√u := by
  have pos : 0 < n-u := by linarith
  apply le_of_mul_le_mul_left _ pos
  linarith [mul_le_mul_of_nonneg_right (short_ratio hn hu h) hb]

/-- The weighted error has a uniform barrier after dimension 24. -/
theorem barrier (b L H : ℕ → ℝ)
    (pos : ∀ n, 24≤n → 0≤b n ∧ 0≤L n)
    (seed : b 24*L 24 ≤ 1/2)
    (step : ∀ n, 24≤n → b (n+1) ≤ 61/50*b n)
    (split : ∀ n, 24≤n → L (n+1) ≤ 77/100 * L n + H (n+1))
    (tail : ∀ n, 25≤n → b n * H n ≤ 3/500)
    (n : ℕ) (hn : 24≤n) : b n*L n ≤ 1/2 := by
  induction n,hn using Nat.le_induction with
  | base => exact seed
  | succ n hn ih =>
    have a := mul_le_mul_of_nonneg_left (split n hn) (pos (n+1) (by omega)).1
    have g := mul_le_mul_of_nonneg_right (step n hn) (pos n hn).2
    linarith [tail (n+1) (by omega)]

/-- Gaussian counting beyond squared norm n/2 followed by partial summation. -/
def high (n : ℕ) : ℝ := √((18/(n:ℝ))^n)*(((n:ℝ)+4)/n^2)

theorem geometric {n : ℕ} (h : 25≤n) :
    61/50*√((18/((n:ℝ)+1))^(n+1)) ≤ √((18/(n:ℝ))^n) := by
  have hp : (25:ℝ) ≤ n := by exact_mod_cast h
  have pos : (0:ℝ)<n := by linarith
  have m := one_add_mul_le_pow (a:=1/(n:ℝ)) (by
    have : (0:ℝ)<1/(n:ℝ) := by positivity
    linarith) n
  rw [show (1:ℝ)+1/n = (n+1)/n by field_simp,div_pow,
    show 1+(n:ℝ)*(1/n) = 2 by field_simp;ring, le_div_iff₀ (by positivity)] at m
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity),
    pow_succ (18/((n:ℝ)+1)) n,div_pow (18:ℝ) _ n,div_pow (18:ℝ) _ n]
  field_simp
  linarith [show 0 ≤ (n:ℝ)^n by positivity, mul_le_mul_of_nonneg_left m (show 0 ≤ (n:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_right hp (show 0 ≤ (n:ℝ)^n by positivity)]

theorem high_step {n : ℕ} (h : 25≤n) : 61/50*high (n+1) ≤ high n := by
  have hn : (25:ℝ) ≤ n := by exact_mod_cast h
  have pos : (0:ℝ)<n := by linarith
  unfold high
  rw [Nat.cast_add_one,←mul_assoc]
  apply mul_le_mul (geometric h) _ (by positivity) (by positivity)
  field_simp
  nlinarith

theorem high_tail (b : ℕ → ℝ) (small : b 25 ≤ 7)
    (h : ∀ n, 25≤n → 0≤b n ∧ b (n+1) ≤ 61/50*b n)
    (n : ℕ) (hn : 25 ≤ n) : b n * high n ≤ 3/500 := by
  induction n,hn using Nat.le_induction with
  | base =>
    apply le_trans (mul_le_mul_of_nonneg_right small (by unfold high;positivity))
    unfold high
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow, mul_pow,sq_sqrt (by positivity)]
    norm_num
  | succ n hn ih =>
    apply le_trans _ ih
    apply le_trans (mul_le_mul_of_nonneg_right (h n hn).2 (by unfold high;positivity))
    rw [mul_comm _ (b n), mul_assoc]
    exact mul_le_mul_of_nonneg_left (high_step hn) (h n hn).1

theorem wall_seed : wall 25 ≤ 7 := by
  have h : exp 1 < 2719/1000 := by linarith [exp_one_lt_d9]
  unfold wall beta
  apply max_le
  · have he : exp 2 = exp 1 * exp 1 := by rw [←exp_add];norm_num
    rw [he]
    norm_num
    nlinarith [exp_pos 1]
  · have hh : exp (((25:ℕ):ℝ)+4) ≤ (2719/1000)^29 := by
      rw [show (((25:ℕ):ℝ)+4)=((29:ℕ):ℝ)*1 by norm_num, exp_natCast_mul]
      exact pow_le_pow_left₀ (exp_pos _).le h.le 29
    rw [div_le_iff₀ (by positivity), exp_half]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (exp_pos _).le]
    apply le_trans (mul_le_mul_of_nonneg_right hh (by positivity))
    norm_num [Nat.factorial]

theorem large (L : ℕ → ℝ) (pos : ∀ n, 24 ≤ n → 0 ≤ L n)
    (seed : wall 24*L 24 ≤ 1/2)
    (split : ∀ n, 24 ≤ n → L (n+1) ≤ 77/100*L n + high (n+1))
    (n : ℕ) (hn : 24≤n) : wall n*L n ≤ 1/2 := by
  have p (k : ℕ) : 0 ≤ wall k :=
    le_trans (by unfold beta;positivity) (le_max_left (beta 2 2) _)
  apply barrier wall L high (fun k h => ⟨p k,pos k h⟩) seed
    (fun k _ => wall_step (by omega)) split _ n hn
  exact high_tail wall wall_seed (fun k _ => ⟨p k,wall_step (by omega)⟩)

/- Exact integer checks for the small dimensions. No native evaluation. -/
namespace Tables

/-- Row k of Stirling numbers of the second kind, starting at column zero. -/
def stir : ℕ → List ℕ
  | 0 => [1]
  | k+1 =>
    let a := stir k
    0 :: (List.range (k+1)).map fun i => a.getD i 0 + (i+1)*a.getD (i+1) 0

def rise (n j : ℕ) : ℕ :=
  (List.range j).foldl (fun z i => z * (n+4+2*i)) 1

/-- Numerator over ((n+4)u)^m of the normalized response of
`(u-d + d exp(2z))^(-s)` after removing u^(-s). -/
def part (n m d u : ℕ) : ℤ :=
  let a := stir m
  (List.range (m+1)).foldl (fun z j =>
    let c : ℕ := a.getD j 0 * rise n j * d^j * (2*u)^(m-j)
    if (m-j)%2 = 0 then z + (c:ℤ) else z - (c:ℤ)) 0

def low (n m : ℕ) : Bool :=
  let d := (2*(n+4))^m
  let h := (3*(n+4))^m
  let x := 2*(n:ℤ)*part n m 1 2 - (d:ℕ)
  let y := 3*(n:ℤ)*(n-1)*part n m 1 3 - 3*n*part n m 2 3 + 2*(h:ℕ)
  decide (8*x.natAbs ≤ d * 2^((n+4)/2) ∧ 40*y.natAbs ≤ 3*h * 3^((n+4)/2))

def small (n : ℕ) : Bool := (List.range (n-1)).all (fun k => low n (k+2))

/-- Squared norms through 24 need only the squares 0, 1, 4, 9 and 16. -/
def theta : ℕ → List ℕ
  | 0 => [1]
  | n+1 =>
    let a := theta n
    (List.range 25).map fun i =>
      a.getD i 0 + 2*((List.range 4).foldl (fun p j =>
        let u := (j+1)^2
        if u ≤ i then p+a.getD (i-u) 0 else p) 0)

def upRoot (a b : ℕ) : ℕ := (a * 10^12 / b).sqrt + 1

/-- Upper bound in millionths on the mass remaining after shells 1:3 or 1. -/
def mass (n : ℕ) : ℕ :=
  let a := theta n
  let cutoff := if n ≤ 15 then 3 else 1
  let tail := upRoot (18^n*(n+4)^2) (n^n*(4*24^2)^2)
  (List.range 25).foldl (fun t u =>
    if cutoff < u then t + upRoot ((a.getD u 0)^2) (u^(n+4)) else t) tail

/-- Test the two endpoint bounds on B, using e < 2719/1000. -/
def caps (n a b : ℕ) : Bool :=
  decide (2719^4*b^2 < 64*1000^4*a^2 ∧
    2719^(n+4)*((n-1).factorial)^2*2^(2*n)*b^2 <
    4*1000^(n+4)*(n+4)^(2*n)*a^2)

def safe (n : ℕ) : Bool :=
  let (p,q) := if n ≤ 15 then (3,4) else if n = 24 then (1,2) else (15,16)
  caps n (p*10^6) (q*mass n)

set_option maxHeartbeats 20000000 in
theorem contributions : (List.range 14).all (fun i => small (i+2)) = true := by
  decide +kernel

set_option maxHeartbeats 20000000 in
theorem errors : (List.range 23).all (fun i => safe (i+2)) = true := by
  decide +kernel

theorem mark : caps 25 7 1 = true := by decide +kernel
end Tables

namespace PolygonPair

def part (n k j : ℕ) (w z : ℂ) : ℂ :=
  (z^j / z^(k-j)) * (∑ i ∈ range n, (w^j / w^(k-j))^i) * (k.choose j : ℂ)

/-- Every Fourier mode other than the two extremes gives the same value
for both angular offsets. This includes the constant term at even k. -/
theorem same {n k j : ℕ} {w z : ℂ} (hw : IsPrimitiveRoot w n) (hz : z≠0)
    (h1 : j<n) (h2 : k-j<n) :
    part n k j w z = part n k j w 1 := by
  unfold part
  have h0 := hw.ne_zero (by omega)
  by_cases e : j = k-j
  · rw [←e,div_self (pow_ne_zero _ hz)]
    simp
  have ha : w^j / w^(k-j) ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq (pow_ne_zero _ h0)]
    exact fun a => e (hw.pow_inj h1 h2 a)
  have hh : (∑ i ∈ range n, (w^j / w^(k-j))^i) = 0 := by
    apply (mul_eq_zero.mp (show (∑ i ∈ range n, (w^j / w^(k-j))^i) *
      (w^j / w^(k-j)-1) = 0 from ?_)).resolve_right (sub_ne_zero.mpr ha)
    rw [geom_sum_mul,div_pow,←pow_mul,mul_comm,pow_mul,hw.pow_eq_one,
      ←pow_mul,mul_comm,pow_mul,hw.pow_eq_one,one_pow,one_pow,div_one,sub_self]
  simp [hh]

theorem expand (w z : ℂ) (n k : ℕ) :
    (∑ i ∈ range n, (z*w^i + (z*w^i)⁻¹)^k) =
    ∑ j ∈ range (k+1), part n k j w z := by
  simp_rw [add_pow]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  unfold part
  rw [mul_sum,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [inv_pow,mul_pow,mul_pow z (w^i),div_pow]
  simp only [←pow_mul]
  rw [mul_comm i j, mul_comm i (k-j)]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem mismatch {n k : ℕ} {w z : ℂ} (hn : 0<n)
    (hw : IsPrimitiveRoot w n) (hz : z^n = -1) (hk : k≤n) :
    (∑ i ∈ range n, (w^i + (w^i)⁻¹)^k) -
    (∑ i ∈ range n, (z*w^i + (z*w^i)⁻¹)^k) =
    if k=n then 4*(n:ℂ) else 0 := by
  have h0 : z ≠ 0 := fun h => by rw [h,zero_pow hn.ne'] at hz;norm_num at hz
  have one := expand w 1 n k
  simp only [one_mul] at one
  rw [one,expand]
  split_ifs with e
  · subst k
    rw [sum_range_succ,sum_range_succ _ n]
    have mid : (∑ j ∈ range n, part n n j w 1) - (∑ j ∈ range n, part n n j w z) =
        part n n 0 w 1 - part n n 0 w z := by
      rw [← sum_sub_distrib]
      apply sum_eq_single_of_mem 0 (mem_range.mpr hn)
      intro j hj hj'
      rw [same hw h0 (mem_range.mp hj) (by omega),sub_self]
    have left : part n n 0 w 1 - part n n 0 w z = 2*(n:ℂ) := by
      simp [part,hz,hw.pow_eq_one]
      ring
    have right : part n n n w 1 - part n n n w z = 2*(n:ℂ) := by
      simp [part,hz,hw.pow_eq_one]
      ring
    linear_combination mid+left+right
  · apply sub_eq_zero.mpr
    apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    exact (same hw h0 (by omega) (by omega)).symm
end PolygonPair

namespace PolygonPair

theorem wave (t : ℝ) :
    (2:ℂ) * (Real.cos t : ℂ) =
      Complex.exp ((t:ℂ)*Complex.I) + (Complex.exp ((t:ℂ)*Complex.I))⁻¹ := by
  rw [Complex.ofReal_cos,Complex.cos,neg_mul,Complex.exp_neg]
  ring

/-- The first n-1 moments agree, while the nth differs by n 2^(2-n). -/
theorem offset {n k : ℕ} (hn : 0<n) (hk : k≤n) :
    (∑ i ∈ range n, Real.cos (2*(i:ℝ)*π/n)^k) -
    (∑ i ∈ range n, Real.cos ((2*(i:ℝ)+1)*π/n)^k) =
    if k=n then 4*(n:ℝ)/2^n else 0 := by
  let w := Complex.exp (2*(π:ℂ)*Complex.I/n)
  let z := Complex.exp ((π:ℂ)*Complex.I/n)
  have hw : IsPrimitiveRoot w n := Complex.isPrimitiveRoot_exp n hn.ne'
  have pos : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hz : z^n = -1 := by
    unfold z
    rw [←Complex.exp_natCast_mul,show (n:ℂ)*((π:ℂ)*Complex.I/n) = π*Complex.I by field_simp,Complex.exp_pi_mul_I]
  have a (i : ℕ) : (2:ℂ)*(Real.cos (2*(i:ℝ)*π/n):ℂ) = w^i + (w^i)⁻¹ := by
    have e : Complex.exp ((((2*(i:ℝ)*π/n):ℝ):ℂ)*Complex.I) = w^i := by
      unfold w
      rw [←Complex.exp_natCast_mul]
      push_cast
      congr 1
      ring
    rw [wave,e]
  have b (i : ℕ) : (2:ℂ)*(Real.cos ((2*(i:ℝ)+1)*π/n):ℂ) =
      z*w^i + (z*w^i)⁻¹ := by
    have e : Complex.exp (((((2*(i:ℝ)+1)*π/n):ℝ):ℂ)*Complex.I) = z*w^i := by
      unfold w z
      rw [←Complex.exp_natCast_mul,←Complex.exp_add]
      push_cast
      congr 1
      ring
    rw [wave,e]
  apply Complex.ofReal_injective
  apply mul_left_cancel₀ (show (2:ℂ)^k ≠ 0 by norm_num)
  rw [Complex.ofReal_sub, mul_sub]
  simp only [Complex.ofReal_sum,Complex.ofReal_pow,mul_sum,←mul_pow,a,b]
  rw [mismatch hn hw hz hk]
  split_ifs with h
  · subst k
    push_cast
    field_simp
  simp

theorem separation {n i : ℕ} (hn : 0<n) (hi : i<n) :
    2/(n:ℝ)^2 ≤ 1 - Real.cos ((2*(i:ℝ)+1)*π/n) := by
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  have p : (0:ℝ)<n := by positivity
  have q : (i:ℝ)+1≤n := by exact_mod_cast hi
  have s := Real.le_sin_mul (x:=1/(n:ℝ)) (by positivity)
    (by rw [div_le_iff₀ p]; linarith)
  have g : 2/(n:ℝ)^2 ≤ 1-Real.cos (π/n) := by
    rw [show π/(n:ℝ) = 2*(π/2*(1/n)) by ring, Real.cos_two_mul']
    have t := Real.sin_sq_add_cos_sq (π/2*(1/n))
    have u := pow_le_pow_left₀ (by positivity) s 2
    rw [div_pow,one_pow] at u
    rw [show 2/(n:ℝ)^2 = 2 * (1/n^2) by ring]
    linarith
  apply g.trans
  apply sub_le_sub_left
  by_cases h : (2*(i:ℝ)+1)*π/n ≤ π
  · apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h
    rw [div_le_div_iff_of_pos_right p]
    nlinarith [Real.pi_pos]
  · rw [←Real.cos_two_pi_sub ((2*(i:ℝ)+1)*π/n)]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith)
    field_simp
    nlinarith [Real.pi_pos]
end PolygonPair

end DeformLaw
