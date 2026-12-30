module

public import PhysicsCAS.Polygon
public import PhysicsCAS.Radiative

/-! Jets of two blocks, symmetry of the full sum, and splitting of two eigenvalues. -/
@[expose] public section
noncomputable section
namespace HessianLaw
open Real Finset
set_option maxHeartbeats 2600000

section PowerSums
open MvPolynomial
variable {ι σ R : Type*} [Fintype ι] [Fintype σ] [CommRing R] [Algebra ℝ R]

/-- The two evaluations can take values in mixed second jets. The first block
already has the reflection symmetry, so only the other block needs testing. -/
theorem combined
    (f g : MvPolynomial ι ℝ →ₐ[ℝ] R) (u v : MvPolynomial σ ℝ →ₐ[ℝ] R)
    (split : ∀ i, ∃ a, f (psum ι ℝ i) = a + u (psum σ ℝ i) ∧
      g (psum ι ℝ i) = a + v (psum σ ℝ i))
    (test : ∀ i, 1 ≤ i → i ≤ Fintype.card σ → u (psum σ ℝ i) = v (psum σ ℝ i))
    {P : MvPolynomial ι ℝ} (sym : P.IsSymmetric) : f P = g P := by
  apply RadiativeLaw.symmetric f g _ sym
  intro i _ _
  obtain ⟨a, h, k⟩ := split i
  rw [h,k,RadiativeLaw.symmetric u v test (psum_isSymmetric σ ℝ i)]

end PowerSums

theorem radicals {a b x y : ℝ} (ha : 0<a) (hb : 0<b) :
    x*√a+y*√b=0 ↔ x*y ≤ 0 ∧ x^2*a=y^2*b := by
  have eq : (x*√a)^2 = x^2*a := by rw [mul_pow,Real.sq_sqrt ha.le]
  have eq' : (y*√b)^2 = y^2*b := by rw [mul_pow,Real.sq_sqrt hb.le]
  have h : 0 < √a * √b := by positivity
  have mul : x*y*(√a*√b) = (x*√a)*(y*√b) := by ring
  constructor
  · intro hy
    have m : x*√a = -(y*√b) := by linarith
    constructor
    · apply le_of_mul_le_mul_right _ h
      rw [mul,m,zero_mul,neg_mul]
      nlinarith [sq_nonneg (y*√b)]
    · rw [← eq, ← eq', m, neg_sq]
  · rintro ⟨hn, hp⟩
    have z : (x*√a)*(y*√b) ≤ 0 := by
      rw [← mul]
      exact mul_nonpos_of_nonpos_of_nonneg hn h.le
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (eq.trans (hp.trans eq'.symm)) with he|he
    · rw [he] at z ⊢
      nlinarith
    · rw [he,neg_add_cancel]

theorem separate {ι : Type*} (I : Finset ι) (u : ι → ℝ)
    (pos : ∀ i ∈ I, 0 < u i) {j : ι} (hj : j ∈ I) :
    1/(∑ i ∈ I, 1/u i) ≤ u j := by
  have h := single_le_sum (f:= fun i => 1/u i)
    (fun i hi => (one_div_pos.mpr (pos i hi)).le) hj
  simpa only [one_div_one_div] using one_div_le_one_div_of_le (one_div_pos.mpr (pos j hj)) h

theorem isolated {x l t c : ℝ} (hl : 0 < l)
    (ht : 1-5/4*l^2 > 0) (hc : 1/4 < c) (hc' : c < 1)
    (h : (3*l/4)^2 < (1-5/4*l^2)*t)
    (hx : x=0 ∨ t ≤ x^2) : (l*√(1-5/4*l^2)*x) ≠ l^2*(c-1) := by
  intro eq
  rcases hx with hx|hx
  · rw [hx, mul_zero] at eq
    exact (mul_ne_zero (pow_ne_zero _ hl.ne') (sub_ne_zero.mpr hc'.ne)) eq.symm
  · have e : √(1-5/4*l^2)*x = l*(c-1) :=
      mul_left_cancel₀ hl.ne' (by linarith)
    have eg := congrArg (fun x : ℝ => x^2) e
    rw [mul_pow,Real.sq_sqrt ht.le] at eg
    have h₁ : (3*l/4)^2 < (l*(c-1))^2 :=
      (h.trans_le (mul_le_mul_of_nonneg_left hx ht.le)).trans_eq eg
    have h₂ := mul_pos hl (sub_pos.mpr hc)
    have h₃ := mul_pos hl (sub_pos.mpr hc')
    nlinarith [mul_pos (show 0 < 3*l/4+l*(c-1) by linarith)
      (show 0 < 3*l/4-l*(c-1) by linarith)]

/-- Free first and second derivatives of an isolated equal pair give both diagonals. -/
theorem diagonal {p q : ℝ} (hp : p≠0) (hq : q≠0) (a c : ℝ) :
    ∃ u v : ℝ, p*u=a ∧ p*u+q*v=c := by
  refine ⟨a/p,(c-a)/q,?_,?_⟩
  · field_simp
  · field_simp
    ring

/-- A single nonzero mixed witness completes a basis of real symmetric matrices. -/
theorem synthesis {p q y : ℝ} (hp : p≠0) (hq : q≠0) (hy : y≠0)
    (x z a b c : ℝ) :
    ∃ u v w : ℝ, p*u+x*w=a ∧ y*w=b ∧ p*u+q*v+z*w=c := by
  obtain ⟨u,v,h,k⟩ := diagonal hp hq (a-x*(b/y)) (c-z*(b/y))
  refine ⟨u,v,b/y,by linarith,?_,by linarith⟩
  field_simp

open Polygon

def FlatJet (f : ℝ → ℝ → ℝ) : Prop :=
  (∀ B, DifferentiableAt ℝ (fun A => f A B) 0) ∧
  HasDerivAt (fun B => deriv (fun A => f A B) 0) 0 0

/-- Here a correction need only have a vanishing mixed partial at the origin. -/
theorem scale_mixed {f : ℝ → ℝ → ℝ} (hf : FlatJet f) (s d k : ℝ) :
    mixed (fun A B => k * paired 5 s d A B + f A B) = k * mixed (paired 5 s d) := by
  have e : (fun B => deriv (fun A => k * paired 5 s d A B + f A B) 0) =
      fun B => k * first 5 s d B + deriv (fun A => f A B) 0 := by
    funext B
    exact (((first_paired 5 s d B).const_mul k).add (hf.1 B).hasDerivAt).deriv
  have h : (fun B => deriv (fun A => paired 5 s d A B) 0) = first 5 s d :=
    funext (fun B => (first_paired 5 s d B).deriv)
  have h' : HasDerivAt (first 5 s d)
      ((∑ i ∈ range 5, (second (-s) (s*d) (0+angle 5 i)+second (s*d) (-s) (0+angle 5 i))) /
       (2*(5:ℝ))) 0 := by
    unfold first
    exact (HasDerivAt.fun_sum (u:=range 5) (fun i _ =>
      (partialB (-s) (s*d) 0 (angle 5 i)).add (partialB (s*d) (-s) 0 (angle 5 i)))).div_const _
  unfold mixed
  rw [e,h,h'.deriv]
  exact ((h'.const_mul k).add hf.2).deriv.trans (add_zero _)

def energy (l d H G : ℝ) (f : ℝ → ℝ → ℝ) (A B : ℝ) :=
  (-10 * G * H^4 * exp (4*l^2)) * paired 5 (4*l^2) d A B + f A B

def Law (a c : ℚ) : Prop :=
  ∀ l d H G : ℝ, 0<l → (a:ℝ)≤d → 0≤G → ∀ f, FlatJet f →
    (c:ℝ)*G*H^4*l^8 ≤ 2*mixed (energy l d H G f)/l^2

/-- From the full paired exponential, including the angle-independent exponential. -/
theorem bound {a k c : ℚ} (hp : Guaranteed 5 a k) (hg : 0 ≤ k ∧ c = 20*4^5*k) :
    Law a c := by
  intro l d H G hl hd hG f hf
  have zero : Protected (fun _ _ => 0) := fun _ => hasDerivAt_const _ _
  have z := hp (4*l^2) d (by positivity) hd _ zero
  rw [unchanged zero] at z
  have hk : 0 ≤ (k:ℝ) := by exact_mod_cast hg.1
  have one : 1 ≤ exp (4*l^2) := Real.one_le_exp (by positivity)
  have ez : (k:ℝ)*(4*l^2)^5 ≤ exp (4*l^2) * -mixed (paired 5 (4*l^2) d) :=
    z.trans (le_mul_of_one_le_left (by exact le_trans (by positivity) z) one)
  unfold energy
  rw [scale_mixed hf,hg.2]
  apply (le_div_iff₀ (by positivity : 0<l^2)).2
  push_cast
  linarith only [mul_le_mul_of_nonneg_left ez (by positivity : 0 ≤ 20 * G * H^4)]

/-- The trace and determinant determine the splitting, with no sign assumption on the matrix. -/
theorem discriminant {a b c fast slow : ℝ} (trace : fast + slow = a + c)
    (det : fast*slow = a*c-b^2) :
    (fast-slow)^2 = (a-c)^2 + 4*b^2 := by
  nlinarith [congrArg (fun x : ℝ => x^2) trace]

theorem split {a b c fast slow : ℝ} (trace : fast + slow = a + c)
    (det : fast*slow = a*c-b^2) (ord : slow ≤ fast) :
    2*|b| ≤ fast-slow ∧ |a-c| ≤ fast-slow := by
  have h := discriminant trace det
  constructor
  · nlinarith [sq_nonneg (a-c), sq_abs b, abs_nonneg b]
  · nlinarith [sq_abs (a-c), sq_nonneg b, abs_nonneg (a-c)]

def Gap (a c : ℚ) : Prop :=
  ∀ l d H G : ℝ, 0<l → (a:ℝ)≤d → 0≤G → ∀ f, FlatJet f →
    ∀ X Y Z fast slow : ℝ, |Y| = |mixed (energy l d H G f)/l^2| →
    fast + slow = X + Z → fast*slow = X*Z-Y^2 → slow ≤ fast →
    (c:ℝ)*G*H^4*l^8 ≤ fast-slow

theorem gap {a c : ℚ} (h : Law a c) : Gap a c := by
  intro l d H G hl hd hg f hf X Y Z u v hy ht hx ho
  have b := h l d H G hl hd hg f hf
  refine b.trans (le_trans ?_ (split ht hx ho).1)
  rw [hy,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)

/-- With a measured diagonal separation, the same calculation controls the rotation. -/
theorem angle_bound {t a b c u v y z : ℝ} (ht : u+v=a+c) (hd : u*v=a*c-b^2)
    (ho : v ≤ u) (htheta : |t| * (u-v) = 2*|b|)
    (hy : 0<y) (h : y ≤ |a-c|) (hb : |b| ≤ z) :
    |t| ≤ 2*z/y := by
  apply (le_div_iff₀ hy).2
  exact (mul_le_mul_of_nonneg_left (h.trans (split ht hd ho).2) (abs_nonneg t)).trans
    (by linarith)

/-- Exact displacement from the two unmixed diagonal entries. -/
theorem displacement {a b c u v : ℝ} (ht : u+v=a+c) (hd : u*v=a*c-b^2)
    (ho : v ≤ u) (h : c<a) :
    0 ≤ u-a ∧ u-a=c-v ∧ u-a ≤ b^2/(a-c) := by
  have d := (split ht hd ho).2
  rw [abs_of_pos (sub_pos.mpr h)] at d
  refine ⟨by linarith, by linarith, (le_div_iff₀ (sub_pos.mpr h)).2 ?_⟩
  nlinarith [sq_nonneg (u-a), congrArg ((u-a)*·) ht, congrArg (a*·) ht]

end HessianLaw
