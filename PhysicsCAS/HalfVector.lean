module

public import PhysicsCAS.HalfRigid
public import Mathlib.LinearAlgebra.Matrix.Symmetric

set_option autoImplicit false
set_option maxHeartbeats 2500000
@[expose] public section
noncomputable section
namespace CopyBound.Half
open Matrix Finset Nearest
open scoped ComplexConjugate ComplexOrder

/-! Euclidean estimates in coordinates. The pairing in quad remains
bilinear, while size uses complex conjugation. -/

def quad (A : Tensor) (x : Vector3) := x ⬝ᵥ A *ᵥ x

theorem sz_nn (x : Vector3) : 0≤size x := sum_nonneg fun _ _ => sq_nonneg _

theorem sz_pos {x : Vector3} (h : x≠0) : 0<size x := by
  refine (sz_nn _).lt_of_ne (Ne.symm fun a => h ?_)
  funext i
  have f := (sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg ‖x k‖).mp a i (mem_univ i)
  simpa using f

theorem sz_star (x : Vector3) : size (star x) = size x := by simp [size]

theorem sz_smul (t : ℂ) (x : Vector3) : size (t•x)=‖t‖^2*size x := by
  simp [size,mul_pow,Finset.mul_sum]

theorem sz_dot (x : Vector3) : star x ⬝ᵥ x=(size x:ℂ) := by
  simp [dotProduct,size,Complex.conj_mul']

theorem sz_mul (A : Tensor) (x : Vector3) :
    star x ⬝ᵥ (Aᴴ*A) *ᵥ x=↑(size (A *ᵥ x)) := by
  rw [←sz_dot,star_mulVec,←mulVec_mulVec,dotProduct_mulVec]

theorem sz_adj {A : Tensor} (s : A.IsSymm) (x : Vector3) :
    size (Aᴴ *ᵥ x)=size (A *ᵥ star x) := by
  rw [mulVec_conjTranspose,sz_star,←mulVec_transpose,s.eq]

theorem sz_pair (x y : Vector3) :
    size (x+y)+size (x-y)=2*(size x+size y) := by
  apply Complex.ofReal_injective
  push_cast
  simp only [←sz_dot,star_add,star_sub,add_dotProduct,sub_dotProduct,dotProduct_add,dotProduct_sub]
  ring

theorem cauchy (x y : Vector3) : ‖x ⬝ᵥ y‖^2 ≤ size x * size y := by
  apply le_trans _ (Finset.sum_mul_sq_le_sq_mul_sq univ (fun i => ‖x i‖) (fun i => ‖y i‖))
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa [dotProduct] using (norm_sum_le (s:=univ) (f:=fun i => x i * y i))

theorem polar {A : Tensor} (s : A.IsSymm) (x y : Vector3) :
    4 * ‖y ⬝ᵥ A *ᵥ x‖ ≤ ‖quad A (x+y)‖+‖quad A (x-y)‖ := by
  have h : quad A (x+y)-quad A (x-y)=4*(y ⬝ᵥ A *ᵥ x) := by
    simp only [quad,mulVec_add,mulVec_sub,add_dotProduct,sub_dotProduct,dotProduct_add,dotProduct_sub]
    rw [s.dotProduct_mulVec_comm (x:=x) (y:=y)]
    ring
  have q := norm_sub_le (quad A (x+y)) (quad A (x-y))
  rw [h,norm_mul] at q
  simpa using q

theorem direction {A : Tensor} (s : A.IsSymm) {x : Vector3}
    (hx : x≠0) (hy : A *ᵥ x≠0) :
    ∃ z : Vector3, z≠0 ∧ size (A *ᵥ x) * size z^2 ≤ ‖quad A z‖^2 * size x := by
  let y := star (A *ᵥ x)
  let r := Real.sqrt (size (A *ᵥ x)/size x)
  let u := (r:ℂ)•x
  have px := sz_pos hx
  have py := sz_pos hy
  have pr : 0<r := by unfold r; positivity
  have r2 : r^2*size x = size (A *ᵥ x) := by
    rw [show r^2=size (A *ᵥ x)/size x from Real.sq_sqrt (by positivity)]
    field_simp
  have sy : size y=size (A *ᵥ x) := sz_star _
  have su : size u=size (A *ᵥ x) := by
    unfold u
    rw [sz_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pr,r2]
  have lam : ‖y ⬝ᵥ A *ᵥ u‖=r*size (A *ᵥ x) := by
    unfold u y
    rw [mulVec_smul,dotProduct_smul,sz_dot,smul_eq_mul,norm_mul,Complex.norm_real,
      Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos pr,abs_of_pos py]
  have p := polar s u y
  rw [lam] at p
  have k := sz_pair u y
  rw [su,sy] at k
  suffices ∃ z : Vector3, z≠0 ∧ r*size z≤‖quad A z‖ by
    obtain ⟨z,n,h⟩ := this
    refine ⟨z,n,?_⟩
    have b := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg pr.le (sz_nn z)) h 2) px.le
    rw [←r2]
    nlinarith only [b]
  by_contra! bad
  have bound (v : Vector3) : ‖quad A v‖≤r*size v := by
    by_cases e : v=0
    · simp [e,quad,size]
    exact (bad v e).le
  by_cases l : u+y=0
  · have m : u-y≠0 := by
      intro h
      rw [l,h] at k
      simp [size] at k
      unfold size at py
      linarith
    nlinarith only [p,congrArg (r * ·) k,bound (u+y),bad _ m]
  nlinarith only [p,congrArg (r * ·) k,bound (u-y),bad _ l]


end CopyBound.Half
