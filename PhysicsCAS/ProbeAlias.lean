module

public import PhysicsCAS.ProbeCover
public import Mathlib.Data.Nat.Choose.Sum

/-! A common false law for every possible dataset at and above the
threshold. Its coefficients are fixed before the path is given. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace PolynomialProbe.Robust.Relative
open Set Real
variable {d : ℕ} {ρ : ℝ} {f : ℝ → ℂ} {T : Set ℝ}

/-- Imaginary part of (X+iY)^d, in the same monomial basis as the test. -/
def aliasLaw (d : ℕ) : Coeff :=
  fun k j => if k=d then d.choose j * (Complex.I ^ j).im else 0

theorem active (hd : 0<d) : aliasLaw d d 1 ≠ 0 := by
  simp [aliasLaw,hd.ne']

theorem formula (d : ℕ) (z : ℂ) : block (aliasLaw d) d z = (z^d).im := by
  have u : (z.im:ℂ)*Complex.I + z.re = z := by rw [add_comm,Complex.re_add_im]
  conv_rhs => rw [←u,add_pow,Complex.im_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_pow,←Complex.ofReal_pow,←Complex.ofReal_pow]
  simp only [aliasLaw,ite_true,Complex.mul_im,Complex.natCast_im,Complex.natCast_re,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem alias_eq (d : ℕ) (z : ℂ) : test (aliasLaw d) (d+1) z = block (aliasLaw d) d z := by
  rw [test_succ,show test (aliasLaw d) d z=0 from ?_,zero_add]
  exact Finset.sum_eq_zero fun k hk =>
    zeroBlock (fun _ _ => ite_eq_right (Finset.mem_range.mp hk).ne) z

theorem ray_pow (x : ℝ) (n : ℕ) : (ray x)^n=ray (n*x) := by
  induction n with
  | zero => apply Complex.ext <;> simp [ray]
  | succ n ih => rw [pow_succ,ih,ray_mul,Nat.cast_add,Nat.cast_one,add_mul,one_mul]

theorem line_zero (hd : 0<d) (i : Fin d) (R : ℝ) :
    test (aliasLaw d) (d+1) (R • line i)=0 := by
  have shift : (d:ℝ)*(i.val*sector d)=i.val*π := by
    rw [mul_left_comm,(width hd).2]
  rw [alias_eq,homogeneity,formula,line,ray_pow,shift]
  change R^d * sin (i.val*π) = 0
  rw [sin_nat_mul_pi,mul_zero]

theorem obstruction (hd : 0<d) (large : threshold d≤ρ) (f : ℝ → ℂ) :
    ∃ y : ℝ → ℂ, ∀ t, ‖y t-f t‖≤ρ*‖f t‖ ∧ test (aliasLaw d) (d+1) (y t)=0 := by
  choose i R err using (fun t => project hd (f t))
  exact ⟨fun t => R t • line (i t),fun t =>
    ⟨(err t).trans (mul_le_mul_of_nonneg_right large (norm_nonneg _)),line_zero hd _ _⟩⟩

theorem impossible (hd : 0<d) (large : threshold d≤ρ) (f : ℝ → ℂ) (s : Finset ℝ) :
    ¬resolves d ρ f s := by
  obtain ⟨y,h⟩ := obstruction hd large f
  intro w
  exact active hd (w _ y (fun i _ => (h i).1) (fun i _ => (h i).2) d le_rfl 1 hd)

/-- Exact minimax boundary. Equality belongs to the impossible side. -/
theorem sharp (path : Radial f T) (hd : 0<d) (pos : 0≤ρ) :
    (∃ s : Finset ℝ, ↑s ⊆ T ∧ resolves d ρ f s) ↔ ρ < sin (π/(2*d)) := by
  rw [show sin (π/(2*(d:ℝ))) = threshold d by
    unfold threshold sector
    rw [div_mul_eq_div_div_swap]]
  refine ⟨?_,finite path hd pos⟩
  rintro ⟨s,_,w⟩
  exact lt_of_not_ge (fun h => impossible hd h f s w)

end PolynomialProbe.Robust.Relative
