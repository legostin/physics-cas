module

public import PhysicsCAS.GainChange
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option maxHeartbeats 2800000
@[expose] public section
noncomputable section
namespace CopyBound.Gain
open Matrix Finset Nearest Half
open scoped ComplexConjugate

/-! A real orthogonal rotation keeps the imaginary part symmetric and
puts the diagonal of the real part in the needed order. -/

def Ordered (x y : ℝ) := (x≤y ∧ y≤0) ∨ (0≤y ∧ y≤x)

theorem order (d : Fin 3 → ℝ) : ∃ e : Equiv.Perm (Fin 3), Ordered (d (e 1)) (d (e 2)) := by
  let f := Tuple.sort d
  have a : d (f 0)≤d (f 1) := Tuple.monotone_sort d (show (0:Fin 3)≤1 by decide)
  have b : d (f 1)≤d (f 2) := Tuple.monotone_sort d (show (1:Fin 3)≤2 by decide)
  rcases le_total (d (f 1)) 0 with l|l
  · let e : Equiv.Perm (Fin 3) := (Equiv.swap 0 2).trans (Equiv.swap 0 1)
    refine ⟨e.trans f,Or.inl ?_⟩
    change d (f (e 1)) ≤ d (f (e 2)) ∧ d (f (e 2)) ≤ 0
    rw [show e 1=0 by decide,show e 2=1 by decide]
    exact ⟨a,l⟩
  let e : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  refine ⟨e.trans f,Or.inr ?_⟩
  change 0 ≤ d (f (e 2)) ∧ d (f (e 2)) ≤ d (f (e 1))
  rw [show e 1=2 by decide,show e 2=1 by decide]
  exact ⟨l,b⟩

abbrev Real3 := Matrix (Fin 3) (Fin 3) ℝ

theorem real_axes (E : Real3) (s : E.IsSymm) :
    ∃ U : Real3, U*Uᵀ=1 ∧ Uᵀ*U=1 ∧
    (∀ i j, i≠j → (Uᵀ*E*U) i j=0) ∧ Ordered ((Uᵀ*E*U) 1 1) ((Uᵀ*E*U) 2 2) := by
  have h : E.IsHermitian := by rw [IsHermitian,conjTranspose_eq_transpose_of_trivial,s.eq]
  let V : Real3 := h.eigenvectorUnitary
  have a : V*Vᵀ=1 := by
    rw [←conjTranspose_eq_transpose_of_trivial]
    exact h.eigenvectorUnitary.property.2
  have b : Vᵀ*V=1 := by
    rw [←conjTranspose_eq_transpose_of_trivial]
    exact h.eigenvectorUnitary.property.1
  have k : Vᵀ*E*V=diagonal h.eigenvalues := by
    rw [←conjTranspose_eq_transpose_of_trivial]
    have r := h.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at r
    exact r
  obtain ⟨e,f⟩ := order h.eigenvalues
  let U := V.submatrix id e
  have t : Uᵀ*E*U = (diagonal h.eigenvalues).submatrix e e := by
    rw [←k,submatrix_mul _ _ e id e Function.bijective_id,
      submatrix_mul _ _ e id id Function.bijective_id,submatrix_id_id]
    simp only [U,transpose_submatrix]
  refine ⟨U,?_,?_,?_,?_⟩
  · rw [show U=V.submatrix id e from rfl,transpose_submatrix,submatrix_mul_equiv,
      submatrix_id_id,a]
  · rw [show U=V.submatrix id e from rfl,transpose_submatrix,
      ←submatrix_mul _ _ e id e Function.bijective_id,b,submatrix_one_equiv]
  · intro i j n
    rw [t,submatrix_apply,diagonal_apply_ne _ (e.injective.ne n)]
  simpa [t] using f

def embed (V : Real3) : Tensor := V.map Complex.ofRealHom

theorem embed_adj (V : Real3) : (embed V)ᴴ=embed Vᵀ := by
  ext i j : 1
  simp [embed]

theorem first_part (V : Real3) (Q : Tensor) :
    (turn (embed V) Q).map Complex.re = Vᵀ * Q.map Complex.re * V := by
  ext i j : 1
  simp [turn,embed,Matrix.mul_apply,Fin.sum_univ_succ]

theorem axes {Q : Tensor} (s : Q.IsSymm) :
    ∃ U : Tensor, U*Uᴴ=1 ∧ Uᴴ*U=1 ∧ (turn U Q).IsSymm ∧
    (∀ i j, i≠j → ((turn U Q) i j).re=0) ∧
    Ordered ((turn U Q) 1 1).re ((turn U Q) 2 2).re := by
  obtain ⟨V,a,b,x,y⟩ := real_axes _ (s.map Complex.re)
  have r (i j) : (turn (embed V) Q i j).re=(Vᵀ * Q.map Complex.re * V) i j := by
    rw [←first_part]
    rfl
  refine ⟨embed V,?_,?_,?_,fun i j h => (r i j).trans (x i j h),by rwa [r,r]⟩
  · rw [embed_adj,embed,embed,←Matrix.map_mul,a]
    simp
  · rw [embed_adj,embed,embed,←Matrix.map_mul,b]
    simp
  rw [IsSymm,turn,embed_adj,transpose_mul,transpose_mul,s.eq]
  rw [Matrix.mul_assoc]
  rfl


end CopyBound.Gain
