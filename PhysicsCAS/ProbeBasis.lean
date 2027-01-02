module

public import PhysicsCAS.CurvatureProbe

/-! Homogeneous blocks for polynomial tests on two noisy scalar readings.
Rows contain the coefficients of X^(k−j) Y^j for each total degree k. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace PolynomialProbe.Robust
open Polynomial Set

abbrev Coeff := ℕ → ℕ → ℝ
abbrev Errors := ℕ → ℂ

def block (p : Coeff) (k : ℕ) (z : ℂ) :=
  ∑ j ∈ Finset.range (k+1), p k j * z.re^(k-j) * z.im^j

/-- Degrees strictly below D. -/
def test (p : Coeff) (D : ℕ) (z : ℂ) :=
  ∑ k ∈ Finset.range D, block p k z

def dir (j : ℕ) : ℂ := ⟨1,j⟩

def scaled (p : Coeff) (d : ℕ) (j : ℕ) (e : ℂ) (t : ℝ) :=
  ∑ k ∈ Finset.range (d+1), t^(d-k) * block p k (dir j+t • e)

theorem leading (p : Coeff) (d j : ℕ) (e : ℂ) :
    scaled p d j e 0 = block p d (dir j) := by
  unfold scaled
  rw [Finset.sum_range_succ,Finset.sum_eq_zero (s:=Finset.range d)]
  · simp
  intro i hi
  have h : d-i≠0 := Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi)
  rw [zero_pow h,zero_mul]

theorem homogeneity (p : Coeff) (k : ℕ) (z : ℂ) (t : ℝ) :
    block p k (t • z) = t^k*block p k z := by
  simp only [block,Finset.mul_sum,Complex.smul_re,Complex.smul_im,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have h : k-i+i=k := Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  rw [mul_pow,mul_pow,show t^k=t^(k-i)*t^i by rw [←pow_add,h]]
  ring

theorem atScale (p : Coeff) (d j : ℕ) (e : ℂ) {r : ℝ} (hr : 0<r) :
    scaled p d j e r⁻¹ = (r⁻¹)^d*test p (d+1) (r • dir j + e) := by
  have eq : dir j + r⁻¹ • e = r⁻¹ • (r • dir j + e) := by
    rw [smul_add,inv_smul_smul₀ hr.ne']
  rw [scaled,test,Finset.mul_sum,eq]
  apply Finset.sum_congr rfl
  intro k hk
  rw [homogeneity,←mul_assoc,←pow_add,
    Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]

theorem test_succ (p : Coeff) (d : ℕ) (z : ℂ) :
    test p (d+1) z = test p d z + block p d z := Finset.sum_range_succ ..

theorem axis (p : Coeff) (d j : ℕ) :
    block p d (dir j) = read d (fun k => C (p d k)) 0 j := by
  simp [block,dir,expand]

theorem detect {p : Coeff} {d : ℕ} (zero : ∀ j : Fin (d+1), block p d (dir j)=0) :
    ∀ j ≤ d, p d j=0 := by
  let q := fun k => Polynomial.C (p d k)
  have vanish : slice d q 0 = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      ((Nat.cast_injective (R:=ℝ)).comp (Fin.val_injective (n:=d+1)))
    · intro i
      exact (axis p d i).symm.trans (zero i)
    rw [Fintype.card_fin]
    refine Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.mpr ?_)
    intro j hj
    rw [coeffSlice,ite_eq_right hj.not_ge]
  intro j hj
  simpa [q,coeffSlice,hj] using congrArg (fun v : ℝ[X] => v.coeff j) vanish

theorem zeroBlock {p : Coeff} {d : ℕ} (h : ∀ j ≤ d, p d j=0) (z : ℂ) :
    block p d z=0 := by
  exact Finset.sum_eq_zero fun j hj => by simp [h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]

end PolynomialProbe.Robust
