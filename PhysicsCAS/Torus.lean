module

public import PhysicsCAS.Shield
public import Mathlib.Tactic.FinCases
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! Toroidal log-radius profiles and the cost of an isometric two-angle completion. -/
@[expose] public section
noncomputable section
namespace TorusLaw
open Real Finset Matrix
set_option maxHeartbeats 1800000

variable {n : ℕ}

theorem common {l x y : ℝ} (hl : 0 < l) (hx : x < 1) (hy : y ≤ 1) :
    0 < l * (1-(x+y)/2) := by
  exact mul_pos hl (by linarith)

theorem mass (l u v : ℝ) :
    -(l*(cos u+cos v)/2-l) = l*((1-cos u)+(1-cos v))/2 := by ring

theorem gauge (l u v s : ℝ) :
    l*(s*cos u+(-s)*cos v)/2 = s*l*((1-cos v)-(1-cos u))/2 := by ring

theorem distinct (s : ℝ) (h : s ≠ 0) (a : ℝ) (ha : a = s) : a ≠ -s := by
  intro t
  apply h
  linarith

theorem product (x y : ℝ) :
    2 * sin x * sin y = cos (x-y) - cos (x+y) := by
  rw [cos_sub, cos_add]
  ring

theorem squareSum (x : Fin n → ℝ) (h : ∑ i, cos (2*x i) = 0) :
    ∑ i, sin (x i)^2 = (n:ℝ)/2 := by
  simp only [sin_sq_eq_half_sub, div_eq_mul_inv, sum_sub_distrib, ← Finset.sum_mul, h,
    zero_mul, sub_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem cross (x y : Fin n → ℝ) (h : ∑ i, cos (x i - y i) = 0)
    (k : ∑ i, cos (x i + y i) = 0) :
    ∑ i, sin (x i)*sin (y i) = 0 := by
  have u : 2 * ∑ i, sin (x i)*sin (y i) = 0 := by
    rw [mul_sum]
    simp only [← mul_assoc, product, sum_sub_distrib, h, k, sub_zero]
  linarith

theorem pullback (l x y : ℝ) (h : l ≠ 0) :
    l^2 * (((x-y)/l)^2 + ((x+y)/l)^2) = 2*(x^2+y^2) := by
  field_simp
  ring

theorem metric {n p l r a : ℝ}
    (h : p*r^2*a^2 = 2*(l - n*l^2/8)) :
    n/2 * (l/2)^2 + p/2 * (r*a)^2 = l := by
  linarith

theorem impossible {u v m : ℝ} (hv : 0 ≤ v) (hm : m < u) : u + v ≠ m := by
  intro t
  linarith

abbrev Vec (m : ℕ) := Fin m → ℝ

theorem positive {p : Vec n} (hp : p ≠ 0) : 0 < p ⬝ᵥ p := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hp
  change p i ≠ 0 at hi
  unfold dotProduct
  exact sum_pos' (fun j _ => mul_self_nonneg _) ⟨i,mem_univ _,mul_self_pos.mpr hi⟩

theorem five (a b c p y : Vec n)
    (ha : 0 < a ⬝ᵥ a) (hb : 0 < b ⬝ᵥ b) (hc : 0 < c ⬝ᵥ c)
    (hp : 0 < p ⬝ᵥ p) (hy : y ≠ 0)
    (hab : a ⬝ᵥ b = 0) (hac : a ⬝ᵥ c = 0) (hbc : b ⬝ᵥ c = 0)
    (hap : a ⬝ᵥ p = 0) (hbp : b ⬝ᵥ p = 0) (hcp : c ⬝ᵥ p = 0)
    (hay : a ⬝ᵥ y = 0) (hby : b ⬝ᵥ y = 0) (hcy : c ⬝ᵥ y = 0)
    (hpy : p ⬝ᵥ y = 0) : 5 ≤ n := by
  let f : Fin 5 → Vec n := ![a,b,c,p,y]
  have pos : ∀ i, 0 < f i ⬝ᵥ f i := by
    have hy' := positive hy
    intro i
    fin_cases i <;> simp [f] <;> assumption
  have ort : ∀ i j, i ≠ j → f i ⬝ᵥ f j = 0 := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp [f] at h ⊢ <;>
      first | assumption | rwa [dotProduct_comm]
  apply ShieldLaw.dimension f (fun i => (f i ⬝ᵥ f i)⁻¹ • f i) one_ne_zero
  intro i j
  change ((f i ⬝ᵥ f i)⁻¹ • f i) ⬝ᵥ f j = _
  rw [smul_dotProduct,smul_eq_mul]
  by_cases h : i=j
  · subst j
    simp [(pos i).ne']
  · simp [h, ort i j h]

theorem line (a b c p q : Vec n)
    (ha : 0 < a ⬝ᵥ a) (hb : 0 < b ⬝ᵥ b) (hc : 0 < c ⬝ᵥ c)
    (hp : 0 < p ⬝ᵥ p)
    (hab : a ⬝ᵥ b = 0) (hac : a ⬝ᵥ c = 0) (hbc : b ⬝ᵥ c = 0)
    (hap : a ⬝ᵥ p = 0) (hbp : b ⬝ᵥ p = 0) (hcp : c ⬝ᵥ p = 0)
    (haq : a ⬝ᵥ q = 0) (hbq : b ⬝ᵥ q = 0) (hcq : c ⬝ᵥ q = 0)
    (dim : ¬5 ≤ n) : ∃ t : ℝ, q = t • p := by
  let t := (p ⬝ᵥ q)/(p ⬝ᵥ p)
  refine ⟨t, sub_eq_zero.mp ?_⟩
  by_contra h
  apply dim (five a b c p _ ha hb hc hp h hab hac hbc hap hbp hcp ?_ ?_ ?_ ?_)
  · simp [dotProduct_sub, dotProduct_smul, hap, haq]
  · simp [dotProduct_sub, dotProduct_smul, hbp, hbq]
  · simp [dotProduct_sub, dotProduct_smul, hcp, hcq]
  · simp [dotProduct_sub, dotProduct_smul, smul_eq_mul, t, hp.ne']

/-- At a maximum of squared distance, the normal projection of the second
derivative has positive determinant. The flat Gauss identity rules out one
normal direction. The all-ones vector accounts for fixed volume. -/
theorem dimension (a b c p q r h : Vec n)
    (ha : 0 < a ⬝ᵥ a) (hb : 0 < b ⬝ᵥ b) (hc : 0 < c ⬝ᵥ c)
    (hab : a ⬝ᵥ b = 0) (hac : a ⬝ᵥ c = 0) (hbc : b ⬝ᵥ c = 0)
    (hap : a ⬝ᵥ p = 0) (hbp : b ⬝ᵥ p = 0) (hcp : c ⬝ᵥ p = 0)
    (haq : a ⬝ᵥ q = 0) (hbq : b ⬝ᵥ q = 0) (hcq : c ⬝ᵥ q = 0)
    (har : a ⬝ᵥ r = 0) (hbr : b ⬝ᵥ r = 0) (hcr : c ⬝ᵥ r = 0)
    (gauss : p ⬝ᵥ r = q ⬝ᵥ q)
    (hill : (h ⬝ᵥ q)^2 < (h ⬝ᵥ p)*(h ⬝ᵥ r)) : 5 ≤ n := by
  have hp : p ≠ 0 := by
    intro h0
    rw [h0, dotProduct_zero, zero_mul] at hill
    exact (sq_nonneg _).not_gt hill
  by_contra hn
  have useLine := line a b c p
  obtain ⟨t,rfl⟩ := useLine q ha hb hc (positive hp) hab hac hbc hap hbp hcp haq hbq hcq hn
  obtain ⟨u,rfl⟩ := useLine r ha hb hc (positive hp) hab hac hbc hap hbp hcp har hbr hcr hn
  simp only [dotProduct_smul,smul_dotProduct,smul_eq_mul] at gauss hill
  have he : u=t^2 := mul_right_cancel₀ (positive hp).ne' (by linarith only [gauss])
  rw [he] at hill
  linarith

theorem flatJet {a b c : ℝ} (h : a+b=0) (k : a+c=0) : b=c := by
  linarith

theorem peak {a b c d : ℝ} (hd : 0 < d)
    (h : ∀ x y : ℝ, d*(x^2+y^2) + a*x^2 + 2*b*x*y + c*y^2 ≤ 0) :
    b^2 < a*c := by
  have ha : a < 0 := by linarith [h 1 0]
  have hu : 0 < d*(b^2+(-a)^2) :=
    mul_pos hd (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (by linarith)))
  have hv : a*(a*c-b^2) < 0 := by linarith only [h b (-a), hu]
  by_contra hn
  exact (mul_nonneg_of_nonpos_of_nonpos ha.le (sub_nonpos.mpr (le_of_not_gt hn))).not_gt hv

/-- In a flat ambient kinetic metric a velocity-independent force at the
same point cannot supply two different normal accelerations. -/
theorem truncation {force curvature u v : ℝ} (hc : curvature ≠ 0) (h : u^2 ≠ v^2)
    (hu : force = u^2*curvature) (hv : force = v^2*curvature) : False :=
  h (mul_right_cancel₀ hc (hu.symm.trans hv))

theorem deficit {x n : ℝ} (hx : 0 < x) (hn : n*x < 8) : 0 < x-n*x^2/8 := by
  linarith [mul_pos hx (sub_pos.mpr hn)]

theorem cubic (A B x y : ℝ) :
    4*(A*cos x+B*cos y)^3 =
      A^3*(3*cos x+cos (3*x)) + B^3*(3*cos y+cos (3*y))
      + 3*A^2*B*(2*cos y+cos (2*x+y)+cos (2*x-y))
      + 3*A*B^2*(2*cos x+cos (x+2*y)+cos (x-2*y)) := by
  rw [cos_three_mul, cos_three_mul, cos_add, cos_sub, cos_add, cos_sub,
    cos_two_mul, cos_two_mul]
  ring

section Fourier
open Polynomial
variable {K F : Type*} [Field K] [CharZero K] [Field F] {z : K} {u : F}
  {N m k p a : ℕ}

/-- Integer Fourier values descend to any root of the same cyclotomic polynomial. -/
theorem descent (hn : 0 < N) (hz : IsPrimitiveRoot z N)
    (hu : (cyclotomic N F).IsRoot u) (w : Fin n → ℤ) (e : Fin n → ℕ) (r : ℤ)
    (he : ∑ i, (w i:K) * z^(e i) = r) :
    ∑ i, (w i:F) * u^(e i) = r := by
  let f : ℤ[X] := (∑ i, (w i:ℤ[X])*X^(e i)) - (r:ℤ[X])
  have hd : cyclotomic N ℤ ∣ f := by
    rw [cyclotomic_eq_minpoly hz hn]
    apply minpoly.isIntegrallyClosed_dvd (hz.isIntegral hn)
    simp [f,he]
  have h0 : aeval u (cyclotomic N ℤ) = 0 := by
    rw [aeval_def,eval₂_eq_eval_map,map_cyclotomic]
    exact hu
  obtain ⟨q,hq⟩ := hd
  have hv : aeval u f = 0 := by rw [hq, map_mul, h0, zero_mul]
  simpa [f, sub_eq_zero] using hv

/-- A single certificate covers conjugacy in characteristic zero and
conjugacy of the remaining phases in odd characteristic. -/
theorem collapse (hn : 0 < N) (hz : IsPrimitiveRoot z N)
    (hu : (cyclotomic N F).IsRoot u) (hk : (cyclotomic N F).IsRoot (u^k))
    (hm : u^m=1) (h2 : (1:F) ≠ -1)
    (w : Fin n → ℤ) (x y : Fin n → ℕ) (he : ∀ i, (k*x i)%m = (y i)%m)
    (hx : ∑ i, (w i:K)*z^(x i) = 1) (hy : ∑ i, (w i:K)*z^(y i) = -1) : False := by
  have hx' := descent hn hz hk w x 1 (by simpa using hx)
  have hy' := descent hn hz hu w y (-1) (by simpa using hy)
  have heq : ∀ i, (u^k)^(x i)=u^(y i) := by
    intro i
    rw [← pow_mul,pow_eq_pow_mod (k*x i) hm, he i, ← pow_eq_pow_mod (y i) hm]
  simp only [heq,Int.cast_one] at hx'
  simp only [Int.cast_neg,Int.cast_one] at hy'
  exact h2 (hx'.symm.trans hy')

theorem conjugate (hn : 0 < N) (hz : IsPrimitiveRoot z N) (hk : k.Coprime N)
    (w : Fin n → ℤ) (x y : Fin n → ℕ) (he : ∀ i, (k*x i)%N = (y i)%N)
    (hx : ∑ i, (w i:K)*z^(x i) = 1) (hy : ∑ i, (w i:K)*z^(y i) = -1) : False := by
  have : NeZero (N:K) := ⟨by exact_mod_cast hn.ne'⟩
  exact collapse hn hz (isRoot_cyclotomic_iff.mpr hz)
    (isRoot_cyclotomic_iff.mpr (hz.pow_of_coprime k hk)) hz.pow_eq_one
    (by norm_num) w x y he hx hy

theorem odd [Fact (Nat.Prime p)] [CharP F p] [NeZero (m:F)]
    (hn : 0 < p^a*m) (hz : IsPrimitiveRoot z (p^a*m)) (hu : IsPrimitiveRoot u m)
    (hk : k.Coprime m) (h2 : (1:F) ≠ -1)
    (w : Fin n → ℤ) (x y : Fin n → ℕ) (he : ∀ i, (k*x i)%m = (y i)%m)
    (hx : ∑ i, (w i:K)*z^(x i) = 1) (hy : ∑ i, (w i:K)*z^(y i) = -1) : False := by
  apply collapse hn hz _ _ hu.pow_eq_one h2 w x y he hx hy
  · exact isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mpr hu
  · exact isRoot_cyclotomic_prime_pow_mul_iff_of_charP.mpr (hu.pow_of_coprime k hk)

/-- Given two group-algebra elements realizing (p,0) and (q,0), use Bezout. -/
theorem coprime (l r p q : ℤ) (h : l*p+r*q=1) :
    (2*(l*p+r*q)-1=1) ∧ (2*(l*0+r*0)-1=-1) := by simp [h]

end Fourier

end TorusLaw
