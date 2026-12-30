module

public import PhysicsCAS.Deform

/-! Averaging obstructions, normal masses and symmetry at coincident radii. -/
@[expose] public section
noncomputable section
namespace ValleyLaw
open Finset

set_option maxHeartbeats 1600000

/-- A cubic with two stationary points of equal value on a secant is constant. -/
theorem cubic (a b c d : ℝ) (u : c = 0) (v : 3*a+2*b+c = 0)
    (h : a+b+c+d=d) : a = 0 ∧ b = 0 ∧ c = 0 := by
  constructor
  · linarith
  constructor <;> linarith

section Fourier

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A single nontrivial shift of a finite angular grid kills a Fourier mode. -/
theorem cancel (f : ι → ℂ) (s : Equiv.Perm ι) (r : ℂ) (hr : r ≠ 1)
    (h : ∀ i, f (s i) = r * f i) : ∑ i, f i = 0 := by
  have e : r * ∑ i, f i = 1 * ∑ i, f i := by
    rw [Finset.mul_sum,one_mul,← Equiv.sum_comp s f]
    exact sum_congr rfl fun i _ => (h i).symm
  exact (mul_eq_mul_right_iff.mp e).resolve_left hr

/-- A nonnegative polynomial restricted to a translated grid. Its change from
a grid of minima is a sum of modes, each either zero or killed by a shift.
This forces every point of the translated grid to be a minimum. -/
theorem translate (p : ι → ℝ) (f : κ → ι → ℂ)
    (hn : ∀ i, 0 ≤ p i)
    (h : ∀ i, (p i : ℂ) = ∑ k, f k i)
    (hm : ∀ k, (∀ i, f k i = 0) ∨ ∃ (s : Equiv.Perm ι) (r : ℂ),
        r ≠ 1 ∧ ∀ i, f k (s i) = r * f k i) :
    ∀ i, p i = 0 := by
  have e : ∑ i, (p i : ℂ) = 0 := by
    simp_rw [h]
    rw [sum_comm]
    refine sum_eq_zero fun k _ => ?_
    rcases hm k with z | ⟨s,r,hr,hf⟩
    · simp [z]
    exact cancel _ s r hr hf
  have u : ∑ i, p i = 0 := by exact_mod_cast e
  exact fun i => (sum_eq_zero_iff_of_nonneg fun j _ => hn j).mp u i (mem_univ _)

/-- Matching all generator phases forces agreement on their integer span. -/
theorem generate {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (p : G →+ H) (s : Set G) (h : ∀ x ∈ s, p x = 0)
    (x : G) (hx : x ∈ AddSubgroup.closure s) : p x = 0 := by
  have hs : AddSubgroup.closure s ≤ p.ker := (AddSubgroup.closure_le _).mpr (fun {_} hx => h _ hx)
  exact hs hx

/-- A rational witness on short generators excludes a longer relation. -/
theorem obstruction {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (p : G →+ H) (s : Set G) (h : ∀ x ∈ s, p x = 0)
    (x : G) (hx : p x ≠ 0) : x ∉ AddSubgroup.closure s :=
  fun t => hx (generate p s h x t)

end Fourier

theorem split (u v D : ℕ) (h : v ≤ u) (b : u ≤ v+1)
    (a : u+v ≤ D) (e : Even D) : 2*u ≤ D ∧ 2*v ≤ D := by
  obtain ⟨k,hk⟩ := e
  omega

/-- Four independent quartic relations can still miss an order-two phase.
The first coordinate of every relation in the entire quartic ball is even. -/
theorem parity (a b c d x y z t : ℤ)
    (h₁ : a+b = 2*x) (h₂ : b+c = 2*y)
    (h₃ : c+d = 2*z) (h₄ : a-d = 2*t)
    (h : |a|+|b|+|c|+|d|+|x|+|y|+|z|+|t| ≤ 4) : 2 ∣ a := by
  by_contra e
  have pa : 1 ≤ |a| := by rw [abs_eq_max_neg]; omega
  have pb : 1 ≤ |b| := by rw [abs_eq_max_neg]; omega
  have pc : 1 ≤ |c| := by rw [abs_eq_max_neg]; omega
  have pd : 1 ≤ |d| := by rw [abs_eq_max_neg]; omega
  have q : |x|+|y|+|z|+|t| ≤ 0 := by linarith
  have tx : |x| = 0 := by linarith [abs_nonneg x,abs_nonneg y,abs_nonneg z,abs_nonneg t]
  have ty : |y| = 0 := by linarith [abs_nonneg y,abs_nonneg z,abs_nonneg t]
  have tz : |z| = 0 := by linarith [abs_nonneg z,abs_nonneg t]
  have tt : |t| = 0 := by linarith [abs_nonneg t]
  have : a = 0 := by
    linarith [abs_eq_zero.mp tx,abs_eq_zero.mp ty,abs_eq_zero.mp tz,abs_eq_zero.mp tt]
  exact e (by rw [this]; exact dvd_zero _)

/-- In both diagonal clock profiles the last wave is (-2,2).
The perpendicular wave has equal components. -/
theorem diagonal (a b n m r : ℤ) (x : a+r*n-2*m=0) (y : b+r*n+2*m=0)
    (h : |a|+|b|+|n|+|m| ≤ 4) : m = 0 := by
  have : a-b=4*m := by linarith
  simp only [abs_eq_max_neg] at h
  omega

section Mass

variable {ι : Type*} [Fintype ι]

/-- The possible kernel consists exactly of zero radial and complementary
motion and the common kernel of the angular rows. -/
theorem kernel (s : ℝ) (hs : 0 ≤ s) (b u v : ι → ℝ) (hb : ∀ i, 0 < b i) :
    s + ∑ i, b i * (u i ^ 2 + v i ^ 2) = 0 ↔
      s = 0 ∧ ∀ i, u i = 0 ∧ v i = 0 := by
  have hn (i : ι) (_ : i ∈ (univ : Finset ι)) : 0 ≤ b i * (u i ^ 2 + v i ^ 2) :=
    mul_nonneg (hb i).le (by positivity)
  constructor
  · intro h
    have hsum := sum_nonneg hn
    have hu : s = 0 := by linarith
    rw [hu,zero_add] at h
    refine ⟨hu,fun i => ?_⟩
    have ht := (sum_eq_zero_iff_of_nonneg hn).mp h i (mem_univ _)
    have e := (mul_eq_zero.mp ht).resolve_left (hb i).ne'
    constructor <;> nlinarith [sq_nonneg (u i),sq_nonneg (v i)]
  · rintro ⟨r,h⟩
    rw [r,zero_add]
    apply sum_eq_zero
    intro i _
    simp [(h i).1,(h i).2]

/-- The row sum norm of an inverse bounds the gap, using any nonzero
eigenvector and a coordinate of largest absolute value. -/
theorem gap (C l : ℝ) (M : ι → ι → ℝ) (v : ι → ℝ) (i : ι)
    (hi : 0 < |v i|) (hmax : ∀ j, |v j| ≤ |v i|)
    (hp : 0 ≤ l) (hC : ∑ j, |M i j| ≤ C)
    (hv : v i = l * ∑ j, M i j * v j) : 1 ≤ l * C := by
  have e : |∑ j, M i j * v j| ≤ C * |v i| := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right hC hi.le)
    rw [Finset.sum_mul]
    apply sum_le_sum
    intro j _
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hmax j) (abs_nonneg _)
  apply le_of_mul_le_mul_right _ hi
  rw [one_mul,mul_assoc]
  calc
    _ = |l * ∑ j, M i j * v j| := congrArg abs hv
    _ ≤ l * (C * |v i|) := by rw [abs_mul,abs_of_nonneg hp]; exact mul_le_mul_of_nonneg_left e hp

/-- Weighted variance of the squared frequencies controls the bending. -/
theorem bend (R t : ι → ℝ) (h : ∀ i, 0 < R i) :
    (∑ i, R i * t i ^ 2)^2 ≤ (∑ i, R i) * ∑ i, R i * t i ^ 4 := by
  have he : 0 ≤ ∑ i, ∑ j, R i * R j * (t i ^ 2 - t j ^ 2)^2 :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (mul_pos (h i) (h j)).le (sq_nonneg _)
  have e : (∑ i, ∑ j, R i * R j * (t i ^ 2 - t j ^ 2)^2) =
      (∑ i, R i * t i ^ 4) * (∑ j, R j) - 2 * ((∑ i, R i * t i ^ 2) * ∑ j, R j * t j ^ 2) +
      (∑ i, R i) * ∑ j, R j * t j ^ 4 := by
    simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  nlinarith

end Mass

/-- At a transposition-fixed point equivariance of the Hessian H turns
the difference between a tangent and its image into a zero mode. -/
theorem contrast {E : Type*} [AddCommGroup E] [Module ℝ E] (H S : E →ₗ[ℝ] E)
    (h : ∀ x, H (S x) = S (H x)) (v c : E) (r : ℝ) (hr : r ≠ 0)
    (hv : H v = 0) (he : v - S v = r • c) : H c = 0 := by
  have hz : r • H c = 0 := by rw [← map_smul,← he,map_sub,h,hv,map_zero,sub_zero]
  exact (smul_eq_zero.mp hz).resolve_left hr

/-- An affine tangent line leaves a circle at quadratic order, with the
indicated quartic radial penalty. -/
theorem tangent (r t x : ℝ) : r/8 * (1 + (x*t)^2 - 1)^2 = x^4 / 8 * (r * t^4) := by ring

end ValleyLaw
