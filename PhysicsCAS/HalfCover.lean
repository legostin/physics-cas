module

public import PhysicsCAS.HalfProject

set_option autoImplicit false
set_option maxHeartbeats 2500000
@[expose] public section
noncomputable section
namespace CopyBound.Half
open Matrix Finset Nearest
open scoped ComplexConjugate ComplexOrder

/-! At least half of the squared signal power can be explained by one
trace-free square. The estimate holds at every symmetric trace-free input. -/

variable {Q : Tensor}

theorem shift_symm (s : Q.IsSymm) (c : ℂ) : (shifted Q c).IsSymm :=
  s.add (isSymm_one.smul c)

theorem trial_form (Q : Tensor) (c : ℂ) :
    trial Q c= ((power Q+6*‖c/2‖^2 : ℝ) : ℂ) • (1:Tensor) -
      ((shifted Q (c/2))ᴴ*shifted Q (c/2)+shifted Q (c/2)*(shifted Q (c/2))ᴴ) := by
  simp only [trial,central,shifted,conjTranspose_add,conjTranspose_smul,conjTranspose_one,
    Matrix.add_mul,Matrix.mul_add,Matrix.mul_smul,Matrix.smul_mul,mul_one,one_mul,
    star_div₀,star_ofNat,Complex.star_def]
  ext i j : 1
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_pow,
    ←Complex.conj_mul',map_div₀,map_ofNat]
  ring

theorem trial_eval (s : Q.IsSymm) (c : ℂ) (x : Vector3) :
    star x ⬝ᵥ trial Q c *ᵥ x =
    (((power Q+6*‖c/2‖^2)*size x-size (shifted Q (c/2) *ᵥ x)-
      size (shifted Q (c/2) *ᵥ star x) : ℝ) : ℂ) := by
  have k (A : Tensor) : star x ⬝ᵥ (A*Aᴴ) *ᵥ x=↑(size (Aᴴ *ᵥ x)) := by
    simpa using sz_mul Aᴴ x
  rw [trial_form,sub_mulVec,smul_mulVec,one_mulVec,add_mulVec,dotProduct_sub,dotProduct_add,
    dotProduct_smul,smul_eq_mul,sz_dot,sz_mul,k,sz_adj (shift_symm s _)]
  push_cast
  ring

theorem half_power (s : Q.IsSymm) (t : Q.trace=0) :
    ∃ R : Tensor, Fits R ∧ power (Q-R) ≤ power Q / 2 := by
  obtain ⟨_,e⟩ := root3 Q.det
  obtain ⟨c,_,bad⟩ := some_failure t e
  by_contra! missing
  have strict (x : Vector3) (hx : x≠0) :
      2*size (shifted Q (c/2) *ᵥ x) < (power Q+6*‖c/2‖^2)*size x := by
    obtain ⟨R,f,k⟩ := improve t (c/2) hx (shift_symm s _)
    have v := (missing R f).trans_le k
    have a := (div_lt_iff₀ (sz_pos hx)).mp (lt_sub_comm.mp v)
    linarith
  apply bad
  refine posDef_iff_dotProduct_mulVec.mpr ⟨trial_star Q c,fun x hx => ?_⟩
  rw [trial_eval s]
  have k := strict (star x) (by simpa using hx)
  rw [sz_star] at k
  refine Complex.pos_iff.mpr ⟨?_,rfl⟩
  rw [Complex.ofReal_re]
  linarith only [strict x hx,k]

theorem necessary (s : Q.IsSymm) (t : Q.trace=0)
    (h : ∀ R : Tensor, Fits R → power Q/2 ≤ power (Q-R)) : IsRound Q := by
  apply rigidity t
  intro c
  have weak (x : Vector3) :
      2*size (shifted Q (c/2) *ᵥ x) ≤ (power Q+6*‖c/2‖^2)*size x := by
    by_cases hx : x=0
    · simp [hx,size]
    obtain ⟨R,f,k⟩ := improve t (c/2) hx (shift_symm s _)
    have v := (h R f).trans k
    have a := (div_le_iff₀ (sz_pos hx)).mp (le_sub_comm.mp v)
    linarith
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨trial_star Q c,fun x => ?_⟩
  rw [trial_eval s]
  have k := weak (star x)
  rw [sz_star] at k
  refine Complex.nonneg_iff.mpr ⟨?_,rfl⟩
  rw [Complex.ofReal_re]
  linarith only [weak x,k]

end CopyBound.Half
