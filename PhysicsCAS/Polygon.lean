module

public import PhysicsCAS.Vacuum
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Normed.Algebra.Exponential

/-! Protected polygon invariants and the sign of a correlated exponential on their orbit. -/
@[expose] public section
noncomputable section
namespace Polygon
open Real Finset
set_option maxHeartbeats 2800000

/-- We sample each regular polygon at a common angular location. -/
def angle (m i : ℕ) : ℝ := (2*π / (m:ℝ))*i

/-- Half the negative mean second derivative in the angular variable. -/
def response (m : ℕ) (f : ℝ → ℝ) : ℝ :=
  (∑ i ∈ range m, -deriv (deriv f) (angle m i)) / (2*(m:ℝ))

def wave (k : ℕ) (n : ℤ) (t : ℝ) : ℝ := cos t ^ k * cos ((n:ℝ)*t)

theorem mean {m : ℕ} (hm : 0 < m) (n : ℤ) :
    (∑ i ∈ range m, cos ((n:ℝ)*angle m i)) = if (m:ℤ) ∣ n then (m:ℝ) else 0 := by
  have hm' : 0 < (m:ℝ) := by positivity
  split
  · rename_i h
    obtain ⟨q,rfl⟩ := h
    have u (i : ℕ) : cos ((↑((m:ℤ)*q):ℝ)*angle m i)=1 := by
      convert cos_int_mul_two_pi (q*i) using 2
      unfold angle
      push_cast
      field_simp
    simp_rw [u]
    simp
  · rename_i h
    let a := (n:ℝ)*(2*π/m)
    have neq (q : ℤ) : a ≠ q * (2*π) := by
      intro e
      apply h
      refine ⟨q, ?_⟩
      have pos := pi_pos
      dsimp [a] at e
      field_simp at e
      exact_mod_cast e
    have hz : sin (m*a/2) = 0 := by
      convert sin_int_mul_pi n using 2
      unfold a
      field_simp
    have f := sum_cos m neq 0
    rw [hz, zero_mul, zero_div] at f
    simpa [angle, a, mul_assoc] using f

theorem pure {m : ℕ} (hm : 0 < m) (n : ℤ) :
    response m (wave 0 n) = if (m:ℤ) ∣ n then (n:ℝ)^2/2 else 0 := by
  have e : wave 0 n = fun t => cos ((n:ℝ)*t) := by ext; simp [wave]
  have der : deriv (fun t : ℝ => cos ((n:ℝ)*t)) =
      fun t => -sin ((n:ℝ)*t) * n := by
    funext t
    simpa using (((hasDerivAt_id' t).const_mul (n:ℝ)).cos).deriv
  have sec (t : ℝ) : -deriv (fun z => -sin ((n:ℝ)*z) * n) t =
      (n:ℝ)^2 * cos ((n:ℝ)*t) := by
    erw [(((((hasDerivAt_id' t).const_mul (n:ℝ)).sin).neg).mul_const (n:ℝ)).deriv]
    ring
  unfold response
  rw [e, der]
  simp_rw [sec, ← Finset.mul_sum, mean hm n]
  split
  · have : 0 < (m:ℝ) := by positivity
    field_simp
  · simp

theorem half (m : ℕ) {f g : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    response m (fun t => (1/2:ℝ)*(f t+g t)) =
      (response m f + response m g)/2 := by
  have hf' : Differentiable ℝ (deriv f) :=
    (ContDiff.deriv' (n:=1) hf).differentiable (by simp)
  have hg' : Differentiable ℝ (deriv g) :=
    (ContDiff.deriv' (n:=1) hg).differentiable (by simp)
  have df := hf.differentiable (by simp)
  have dg := hg.differentiable (by simp)
  have step : ∀ (a b : ℝ → ℝ), Differentiable ℝ a → Differentiable ℝ b →
      deriv (fun t => (1/2:ℝ)*(a t+b t)) = fun t => (1/2:ℝ)*(deriv a t+deriv b t) := by
    intro a b ha hb
    funext x
    erw [deriv_const_mul _ ((ha x).add (hb x))]
    exact congrArg _ (deriv_fun_add (ha x) (hb x))
  unfold response
  rw [step _ _ df dg,step _ _ hf' hg']
  simp_rw [Finset.sum_neg_distrib,← Finset.mul_sum,Finset.sum_add_distrib]
  ring

theorem walk (m k : ℕ) (n : ℤ) :
    response m (wave (k+1) n) =
    (response m (wave k (n+1)) + response m (wave k (n-1)))/2 := by
  have identity : wave (k+1) n = fun t => (1/2:ℝ)*(wave k (n+1) t+wave k (n-1) t) := by
    funext t
    unfold wave
    push_cast
    rw [sub_mul,add_mul,one_mul,pow_succ,← mul_add,add_comm (cos _),← Real.two_mul_cos_mul_cos]
    ring
  rw [identity]
  apply half <;> unfold wave <;> fun_prop


theorem walk_nonneg {m : ℕ} (hm : 0 < m) (k : ℕ) (n : ℤ) :
    0 ≤ response m (wave k n) := by
  induction k generalizing n with
  | zero =>
    rw [pure hm]
    split <;> positivity
  | succ k ih =>
    rw [walk]
    exact div_nonneg (add_nonneg (ih _) (ih _)) (by norm_num)

theorem below {m : ℕ} (hm : 0 < m) (k : ℕ) (n : ℤ)
    (lo : -(m:ℤ) < n-k) (hi : n+k < m) :
    response m (wave k n) = 0 := by
  induction k generalizing n with
  | zero =>
    rw [pure hm]
    split
    · rename_i h
      rw [Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by omega)]
      norm_num
    · rfl
  | succ k ih =>
    rw [walk,ih (n+1) (by omega) (by omega),ih (n-1) (by omega) (by omega)]
    norm_num

theorem path {m : ℕ} (hm : 0 < m) (k : ℕ) (n : ℤ)
    (h : n+k=m ∨ n-k= -(m:ℤ)) :
    (m:ℝ)^2/2 ≤ 2^k * response m (wave k n) := by
  induction k generalizing n with
  | zero =>
    rw [pure hm]
    rcases (show n=m ∨ n= -(m:ℤ) by omega) with rfl|rfl <;> simp
  | succ k ih =>
    rw [walk,pow_succ (2:ℝ) k]
    have a : 0 ≤ (2:ℝ)^k := by positivity
    rcases h with h|h
    · nlinarith [ih (n+1) (Or.inl (by omega)),
        mul_nonneg a (walk_nonneg hm k (n-1))]
    · nlinarith [ih (n-1) (Or.inr (by omega)),
        mul_nonneg a (walk_nonneg hm k (n+1))]

theorem leading {m : ℕ} (hm : 0 < m) :
    (m:ℝ)^2 ≤ 2^m * response m (wave m 0) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [walk,pow_succ (2:ℝ) k]
  nlinarith [path hm k (0+1) (Or.inl (by omega)),path hm k (0-1) (Or.inr (by omega))]


/-- Single-node Taylor coefficients of minus the second derivative. -/
def coeff (t : ℝ) (k : ℕ) : ℝ :=
  k * cos t ^ k - k * ((k-1:ℕ):ℝ) * cos t ^ (k-2) * sin t ^ 2

theorem node (k : ℕ) (t : ℝ) :
    -deriv (deriv (wave k 0)) t = coeff t k := by
  have e : wave k 0 = fun y => cos y ^ k := by ext; simp [wave]
  have h : deriv (fun y => cos y ^ k) = fun y => k * cos y ^ (k-1)* -sin y := by
    funext y
    exact ((hasDerivAt_cos y).fun_pow k).deriv
  rw [e,h]
  erw [((((hasDerivAt_cos t).fun_pow (k-1)).const_mul (k:ℝ)).mul
    (hasDerivAt_sin t).neg).deriv]
  unfold coeff
  rw [Nat.sub_sub]
  cases k with
  | zero => simp
  | succ n =>
    simp only [Pi.neg_apply]
    rw [Nat.add_one, Nat.succ_sub_one, pow_succ (cos t) n]
    ring

theorem series_node (z t : ℝ) :
    HasSum (fun k : ℕ => z^k / k.factorial * coeff t k)
      ((z*cos t - z^2*sin t^2)*exp (z*cos t)) := by
  let a (k : ℕ) := z^k / k.factorial * (k * cos t ^ k)
  let b (k : ℕ) := z^k / k.factorial * (k * ((k-1:ℕ):ℝ) * cos t ^ (k-2) * sin t ^ 2)
  have re : HasSum (fun k : ℕ => (z*cos t)^k / k.factorial) (exp (z*cos t)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have h : HasSum a (z*cos t * exp (z*cos t)) := by
    rw [← hasSum_nat_add_iff' 1]
    have az : a 0 = 0 := by simp [a]
    rw [Finset.sum_range_one,az,sub_zero]
    apply (re.mul_left (z*cos t)).congr_fun
    intro k
    dsimp [a]
    rw [Nat.factorial_succ, mul_pow, pow_succ, pow_succ (cos t)]
    push_cast
    have hk : 0 < (k.factorial:ℝ) := by positivity
    field_simp
  have j : HasSum b (z^2*sin t^2 * exp (z*cos t)) := by
    rw [← hasSum_nat_add_iff' 2]
    have bz : ∑ i ∈ range 2, b i = 0 := by simp [Finset.sum_range_succ,b]
    rw [bz,sub_zero]
    apply (re.mul_left (z^2*sin t^2)).congr_fun
    intro k
    dsimp [b]
    rw [Nat.factorial_succ,Nat.factorial_succ,Nat.add_sub_cancel,mul_pow,pow_add]
    push_cast
    have hk : 0 < (k.factorial:ℝ) := by positivity
    field_simp
    ring
  rw [sub_mul]
  apply (h.sub j).congr_fun
  intro k
  simp [a,b,coeff,mul_sub]


def L (m : ℕ) (z : ℝ) : ℝ :=
  (∑ i ∈ range m, (z*cos (angle m i) - z^2*sin (angle m i)^2)*exp (z*cos (angle m i))) /
    (2*(m:ℝ))

theorem series (m : ℕ) (z : ℝ) :
    HasSum (fun k : ℕ => z^k / (k.factorial:ℝ) * response m (wave k 0)) (L m z) := by
  have h := hasSum_sum (s:=range m) (fun i _ => series_node z (angle m i))
  unfold L
  apply (h.div_const (2*(m:ℝ))).congr_fun
  intro k
  unfold response
  simp_rw [node,← Finset.mul_sum]
  ring

theorem step_sign {s : ℝ} (hs : 0 ≤ s) (d : ℝ) (k : ℕ) :
    s^k*(d^k-d^2) ≤ (s*d)^k + d^2*(-s)^k := by
  rw [mul_pow]
  have h : -(s^k) ≤ (-s)^k := by
    simpa [abs_pow,abs_of_nonneg hs] using neg_abs_le ((-s)^k)
  linarith [mul_le_mul_of_nonneg_left h (sq_nonneg d)]


/-- A lower bound on the full exponential series for any regular polygon. -/
theorem response_bound {m : ℕ} (hm : 3 ≤ m) {s d : ℝ} (hs : 0 ≤ s) (hd : 1 ≤ d) :
    ((m:ℝ)^2 / (2^m * m.factorial)) * s^m * (d^m-d^2) ≤
      L m (s*d) + d^2*L m (-s) := by
  have pos : 0 < m := by omega
  let f (k : ℕ) := ((s*d)^k + d^2*(-s)^k) / k.factorial * response m (wave k 0)
  have seriesF : HasSum f (L m (s*d)+d^2*L m (-s)) := by
    apply ((series m (s*d)).add ((series m (-s)).mul_left (d^2))).congr_fun
    intro k
    unfold f
    ring
  have sign (k : ℕ) (hk : 2 ≤ k) : 0 ≤ s^k*(d^k-d^2) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (pow_le_pow_right₀ hd hk))
  have nonneg (k : ℕ) : 0 ≤ f k := by
    by_cases h : 2 ≤ k
    · exact mul_nonneg (div_nonneg ((sign k h).trans (step_sign hs d k))
        (by positivity)) (walk_nonneg pos k 0)
    unfold f
    rw [below pos k 0 (by omega) (by omega)]
    simp
  have main : f m ≤ L m (s*d)+d^2*L m (-s) :=
    (seriesF.summable.le_tsum m (fun k _ => nonneg k)).trans_eq seriesF.tsum_eq
  have lead : (m:ℝ)^2 / 2^m ≤ response m (wave m 0) :=
    (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact leading pos)
  apply le_trans _ main
  calc
    _ = (s^m*(d^m-d^2)/m.factorial) * ((m:ℝ)^2/2^m) := by ring
    _ ≤ f m := mul_le_mul (div_le_div_of_nonneg_right (step_sign hs d m) (by positivity))
      lead (by positivity) (div_nonneg ((sign m (by omega)).trans (step_sign hs d m)) (by positivity))


/-- A single paired contribution with exponential coefficients a and b. -/
def one (a b A t : ℝ) := exp (a * cos A * cos t + b * sin A * sin t)

def slope (a b t : ℝ) := b * sin t * exp (a*cos t)

def second (a b t : ℝ) := (b*cos t - a*b*sin t^2) * exp (a*cos t)

theorem partialA (a b t : ℝ) :
    HasDerivAt (fun A => one a b A t) (slope a b t) 0 := by
  have h := ((((hasDerivAt_cos 0).const_mul a).mul_const (cos t)).add
    (((hasDerivAt_sin 0).const_mul b).mul_const (sin t))).exp
  unfold one slope
  convert h using 1
  simp [mul_comm]

theorem partialB (a b t y : ℝ) :
    HasDerivAt (fun B => slope a b (B + y)) (second a b (t+y)) t := by
  have h := (hasDerivAt_id' t).add_const y
  unfold slope second
  convert ((h.sin.const_mul b).mul (h.cos.const_mul a).exp) using 1
  ring

def paired (m : ℕ) (s d A B : ℝ) : ℝ :=
  (∑ i ∈ range m, (one (-s) (s*d) A (B+angle m i) + one (s*d) (-s) A (B+angle m i))) /
     (2*(m:ℝ))

def first (m : ℕ) (s d B : ℝ) : ℝ :=
  (∑ i ∈ range m, (slope (-s) (s*d) (B+angle m i) + slope (s*d) (-s) (B+angle m i))) /
     (2*(m:ℝ))

def mixed (f : ℝ → ℝ → ℝ) := deriv (fun B => deriv (fun A => f A B) 0) 0

theorem first_paired (m : ℕ) (s d B : ℝ) :
    HasDerivAt (fun A => paired m s d A B) (first m s d B) 0 := by
  unfold paired first
  exact (HasDerivAt.fun_sum (u:=range m) (fun i _ =>
    (partialA (-s) (s*d) (B+angle m i)).add (partialA (s*d) (-s) (B+angle m i)))).div_const _

theorem mixed_paired (m : ℕ) (s d : ℝ) :
    -d*mixed (paired m s d) = L m (s*d)+d^2*L m (-s) := by
  have h : (fun B => deriv (fun A => paired m s d A B) 0) = first m s d :=
    funext (fun B => (first_paired m s d B).deriv)
  have h' : HasDerivAt (first m s d)
      ((∑ i ∈ range m, (second (-s) (s*d) (0+angle m i)+second (s*d) (-s) (0+angle m i))) /
       (2*(m:ℝ))) 0 := by
    unfold first
    exact (HasDerivAt.fun_sum (u:=range m) (fun i _ =>
      (partialB (-s) (s*d) 0 (angle m i)).add (partialB (s*d) (-s) 0 (angle m i)))).div_const _
  unfold mixed L
  rw [h,h'.deriv,← mul_div_assoc,← mul_div_assoc,← add_div,
      Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [second,zero_add]
  ring

/-- Arbitrary extra terms flat in the transverse direction on the axis. -/
def Protected (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ B, HasDerivAt (fun A => f A B) 0 0

theorem unchanged {f : ℝ → ℝ → ℝ} (hf : Protected f) (m : ℕ) (s d : ℝ) :
    mixed (fun A B => paired m s d A B + f A B) = mixed (paired m s d) := by
  unfold mixed
  congr 2
  funext B
  have add : HasDerivAt (fun A => paired m s d A B + f A B) (first m s d B + 0) 0 :=
    (first_paired m s d B).add (hf B)
  rw [add.deriv, (first_paired m s d B).deriv,add_zero]

/-- No choice of coefficients of protected terms can undo this mixing. -/
theorem mixing {m : ℕ} (hm : 3 ≤ m) {s d : ℝ} (hs : 0 ≤ s) (hd : 1 ≤ d)
    {f : ℝ → ℝ → ℝ} (hf : Protected f) :
    (m:ℝ)^2 / (2^m * m.factorial) * s^m * (d^(m-1)-d) ≤
      -mixed (fun A B => paired m s d A B + f A B) := by
  rw [unchanged hf]
  have p := response_bound hm hs hd
  rw [← mixed_paired,show d^m-d^2 = (d^(m-1)-d)*d by
    rw [sub_mul,← pow_succ,Nat.sub_add_cancel (by omega)]
    ring] at p
  apply le_of_mul_le_mul_right _ (show 0 < d by linarith)
  linarith


/-- The second regular polygon vanishes on A=0. We use its two
    amplitudes as independent arguments before imposing the physical path. -/
def direction (c t : ℝ) : ℝ × ℝ × ℝ := (0,c,t)
def parameters (c t A : ℝ) : ℝ × ℝ × ℝ := (cos A,sin A*c,sin A*t)

theorem tangent (c t : ℝ) :
    HasDerivAt (parameters c t) (direction c t) 0 := by
  have h := (hasDerivAt_cos 0).prodMk
    (((hasDerivAt_sin 0).mul_const c).prodMk ((hasDerivAt_sin 0).mul_const t))
  simpa [direction] using! h

/-- A differentiable function has zero radial derivative at the origin of
    a plane on which it is invariant under a nontrivial rotation. Only the
    three radial paths are required. -/
theorem rotation {F : ℝ × ℝ × ℝ → ℝ} {c t : ℝ}
    (hc : c ≠ 1) (hf : DifferentiableAt ℝ F (1,0,0))
    (plus : F ∘ parameters 1 0 = F ∘ parameters c t)
    (minus : F ∘ parameters 1 0 = F ∘ parameters c (-t)) :
    HasDerivAt (F ∘ parameters 1 0) 0 0 := by
  let T := fderiv ℝ F (1,0,0)
  have h (u v : ℝ) : HasDerivAt (F ∘ parameters u v) (T (direction u v)) 0 := by
    have g : HasFDerivAt F T (parameters u v 0) := by
      simpa [parameters,T] using hf.hasFDerivAt
    exact g.comp_hasDerivAt _ (tangent _ _)
  have a := (h 1 0).deriv
  have b := (h 1 0).deriv
  rw [plus, (h c t).deriv] at a
  rw [minus, (h c (-t)).deriv] at b
  have e : T (direction c t) + T (direction c (-t)) =
      (2*c) * T (direction 1 0) := by
    rw [← map_add,← smul_eq_mul,← map_smul]
    congr 1
    ext <;> simp [direction]
    ring
  rw [a,b] at e
  have z : (c-1)*T (direction 1 0)=0 := by linarith
  have q := h 1 0
  rw [(mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr hc)] at q
  exact q

theorem invariant {f : ℝ → ℝ → ℝ} {c t : ℝ} (hc : c ≠ 1)
    (sym : ∀ B, ∃ F : ℝ × ℝ × ℝ → ℝ, DifferentiableAt ℝ F (1,0,0) ∧
      (fun A => f A B) = F ∘ parameters 1 0 ∧ F ∘ parameters 1 0 = F ∘ parameters c t ∧
      F ∘ parameters 1 0 = F ∘ parameters c (-t)) : Protected f := by
  intro B
  obtain ⟨F,h,e,a,b⟩ := sym B
  rw [e]
  exact rotation hc h a b

theorem rotation_angle {r : ℕ} (hr : 1 < r) : cos (2*π/r) ≠ 1 := by
  have u : (1:ℝ)<r := by exact_mod_cast hr
  have v : 0 < 2*π/r := by positivity
  have w : 2*π/r < 2*π := div_lt_self (by positivity) u
  rw [Ne,cos_eq_one_iff_of_lt_of_lt (by linarith) w]
  exact v.ne'

/-- The coefficients of a zero circulant correlation at a primitive
    prime root are all equal. The count then contradicts a partial pair. -/
theorem prime_counts {m a b c : ℕ} (hm : m.Prime)
    (ha : 0<a) (hA : a<m) (hb : 0<b) (hB : b<m) :
    a*b ≠ m*c := by
  intro e
  have h : m ∣ a*b := ⟨c,e⟩
  rcases hm.dvd_mul.mp h with h | h
  · exact (Nat.not_dvd_of_pos_of_lt ha hA) h
  · exact (Nat.not_dvd_of_pos_of_lt hb hB) h


open Polynomial in
/-- At an odd prime, no integer correlation polynomial with these counts
    vanishes at a primitive root. Evaluate its putative factorization at 1. -/
theorem prime_moment {m a b : ℕ} (hm : m.Prime) (h2 : 2<m)
    (ha : 0<a) (hA : a<m) (hb : 0<b) (hB : b<m)
    {z : ℂ} (root : IsPrimitiveRoot z m) {P : ℤ[X]}
    (cnt : P.eval 1 = 2*(a:ℤ)*b) : aeval z P ≠ 0 := by
  intro h
  let : Fact m.Prime := ⟨hm⟩
  have j := minpoly.isIntegrallyClosed_dvd (root.isIntegral hm.pos) h
  rw [← cyclotomic_eq_minpoly root hm.pos] at j
  obtain ⟨Q,hQ⟩ := j
  rw [hQ,eval_mul,eval_one_cyclotomic_prime] at cnt
  have d : (m:ℤ) ∣ 2*(a:ℤ)*b := ⟨_,cnt.symm⟩
  have v : m ∣ 2*a*b := by exact_mod_cast d
  rcases hm.dvd_mul.mp v with v | v
  · rcases hm.dvd_mul.mp v with v | v
    · exact (Nat.not_dvd_of_pos_of_lt (by norm_num) h2) v
    · exact (Nat.not_dvd_of_pos_of_lt ha hA) v
  · exact (Nat.not_dvd_of_pos_of_lt hb hB) v


theorem increase {x y : ℝ} (hx : 1 ≤ x) (hy : x ≤ y) {n : ℕ} (hn : 1 ≤ n) :
    x^n-x ≤ y^n-y := by
  have h : 0 ≤ x^(n-1)-1 := sub_nonneg.mpr (one_le_pow₀ hx)
  have j : x^(n-1)-1 ≤ y^(n-1)-1 :=
    by gcongr
  have s := mul_le_mul j hy (show 0 ≤ x by linarith) (h.trans j)
  rwa [sub_mul,sub_mul,one_mul,one_mul,← pow_succ,← pow_succ,
    Nat.sub_add_cancel hn] at s

def Guaranteed (m : ℕ) (a k : ℚ) : Prop :=
  ∀ s d : ℝ, 0 ≤ s → (a:ℝ) ≤ d → ∀ f : ℝ → ℝ → ℝ, Protected f →
    (k:ℝ)*s^m ≤ -mixed (fun A B => paired m s d A B + f A B)

theorem uniform {m : ℕ} {a k : ℚ}
    (ok : 3 ≤ m ∧ 1 ≤ a ∧ k = (m:ℚ)^2/(2^m*m.factorial)*(a^(m-1)-a)) :
    Guaranteed m a k := by
  obtain ⟨hm,h,rfl⟩ := ok
  intro s d hs hd f hf
  have ha : 1 ≤ (a:ℝ) := by exact_mod_cast h
  apply le_trans _ (mixing hm hs (ha.trans hd) hf)
  push_cast
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_left (increase ha hd (by omega)) (by positivity)

theorem window {u A E a b c d : ℝ} (h : u*A=E)
    (ha : 0<a) (hc : 0<c) (lo : a ≤ A) (hi : A ≤ b) (e : c ≤ E) (f : E ≤ d) :
    c/b ≤ u ∧ u ≤ d/a := by
  have p := ha.trans_le lo
  have q := hc.trans_le e
  have g : 0 ≤ u := le_of_mul_le_mul_right (by rw [h,zero_mul]; exact q.le) p
  exact ⟨(div_le_iff₀ (p.trans_le hi)).mpr
    (e.trans (by rw [← h]; exact mul_le_mul_of_nonneg_left hi g)),
    (le_div_iff₀ ha).mpr ((mul_le_mul_of_nonneg_left lo g).trans (h.le.trans f))⟩

theorem conic {m : ℕ} {a b c d x y : ℝ}
    (hx : c^2 = a^m*x^2) (hy : d^2 = b^m*y^2) (h : x^2 + y^2 = 1) :
    b^m*c^2 + a^m*d^2 = a^m*b^m := by
  rw [hx,hy]
  linear_combination a^m*b^m*h

theorem quadratic (a b c d : ℝ) :
    ((a-b)*(c-d))^2 = (a-b)^2*(c-d)^2 := by ring

theorem generators (a b c d : ℝ) :
    (a-b)^2=2*(a^2+b^2)-(a+b)^2 ∧
    (a-b)*(c-d)=2*(a*c+b*d)-(a+b)*(c+d) ∧
    (c-d)^2=2*(c^2+d^2)-(c+d)^2 := by
  constructor
  · ring
  constructor <;> ring

end Polygon
