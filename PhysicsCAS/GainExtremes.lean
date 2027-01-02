module

public import PhysicsCAS.GainBound
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option maxHeartbeats 2800000
@[expose] public section
noncomputable section
namespace CopyBound.Gain
open Matrix Finset Nearest Half
open scoped ComplexConjugate

/-! A diagonal family attains the bound for every permissible pair
of signal power and complex quadratic trace. -/

theorem trace_norm {Q : Tensor} (g : Q.IsSymm) : ‖I₂ Q‖ ≤ power Q := by
  rw [I₂,trace]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  rw [diag_apply,Matrix.mul_apply]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j _
  rw [g.apply i j,norm_mul,sq]

theorem direction_phase (m : ℂ) : ∃ d : ℂ, ‖d‖=1 ∧ d^2*‖m‖=m := by
  by_cases n : m=0
  · exact ⟨1,norm_one,by simp [n]⟩
  obtain ⟨d,h⟩ : ∃ d : ℂ, d^2=m/‖m‖ :=
    ⟨_,Complex.cpow_nat_inv_pow _ (by decide : 2≠0)⟩
  have p := norm_pos_iff.mpr n
  have r := congrArg norm h
  rw [norm_pow,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p,div_self p.ne'] at r
  exact ⟨d,by nlinarith [norm_nonneg d],by rw [h,div_mul_cancel₀ _ (by positivity)]⟩

theorem lower {Q : Tensor} (t : Q.trace=0) {u : ℝ} (v : 0<u)
    (b : ∀ z, size (Q *ᵥ z)≤u*size z)
    (R : Tensor) (f : Fits R) : power Q-3*u/2 ≤ power (Q-R) := by
  obtain ⟨a,z,_,rfl⟩ := f
  have k : ‖quad Q (star z)‖^2 ≤ 3*u/2*(size z^2-‖dot z‖^2/3) := by
    have m := (cauchy (star z) (Q *ᵥ star z)).trans
      (mul_le_mul_of_nonneg_left (b _) (sz_nn _))
    rw [sz_star] at m
    unfold quad
    linarith only [m,mul_le_mul_of_nonneg_left (dot_bound z) v.le]
  have gain := savings (A:=‖a‖) (by positivity : 0<3*u/2) k
  have pair := Complex.re_le_norm (pairing Q (copy a z))
  rw [copy_pair t,norm_mul,Complex.norm_conj] at pair
  rw [Nearest.residual,power_copy,copy_pair t]
  linarith only [pair,gain]

def pair (x y : ℝ) : Tensor :=
  !![⟨x,y⟩,0,0; 0,⟨-x,y⟩,0; 0,0,⟨0,-2*y⟩]

theorem pair_properties (x y : ℝ) :
    (pair x y).IsSymm ∧ (pair x y).trace=0 ∧ power (pair x y)=2*x^2+6*y^2 ∧
    I₂ (pair x y)= ↑(2*x^2-6*y^2 : ℝ) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [IsSymm]
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [pair]
  · apply Complex.ext <;> simp [trace,pair,Fin.sum_univ_succ]
    ring
  · simp [power,pair,Complex.sq_norm,Complex.normSq_apply,Fin.sum_univ_succ]
    ring
  apply Complex.ext <;> simp [pair,I₂,trace,Fin.sum_univ_succ,sq] <;> ring

theorem pair_bound {x y : ℝ} (g : 0≤2*x^2-6*y^2) (z : Vector3) :
    size (pair x y *ᵥ z) ≤ (x^2+y^2)*size z := by
  simp only [size,pair,mulVec,dotProduct,Fin.sum_univ_succ]
  simp [mul_pow,Complex.sq_norm,Complex.normSq_apply]
  nlinarith only [mul_nonneg g (sq_nonneg (z 2).re),mul_nonneg g (sq_nonneg (z 2).im)]


def Data (Q : Tensor) (p : ℝ) (m : ℂ) :=
  Q.IsSymm ∧ Q.trace=0 ∧ power Q=p ∧ I₂ Q=m

theorem pair_optimal {p x y : ℝ} {m d : ℂ} (h : ‖m‖ ≤ p)
    (r : ‖d‖=1) (f : d^2*‖m‖=m) (x2 : x^2=(p+‖m‖)/4) (y2 : y^2=(p-‖m‖)/12) :
    Data (d•pair x y) p m ∧ IsLeast (Errors (d•pair x y)) (p/2-‖m‖/4) := by
  have u := norm_nonneg m
  have b : 2*x^2-6*y^2=‖m‖ := by linarith
  obtain ⟨s,t,j,k⟩ := pair_properties x y
  let Q := d•pair x y
  have a : Q.IsSymm := s.smul d
  have v : Q.trace=0 := by simp [Q,t]
  have w : power Q=p := by rw [smul_power,r,j]; linarith
  have z : I₂ Q=m := by rw [smul_second,k,b,f]
  have l : ∀ R, Fits R → p/2-‖m‖/4 ≤ power (Q-R) := by
    intro R fit
    by_cases zero : p=0
    · linarith only [zero,u,nonneg (Q-R)]
    have pos : 0<x^2+y^2 := by linarith [show 0<p by exact (u.trans h).lt_of_ne (Ne.symm zero)]
    have c (v : Vector3) : size (Q *ᵥ v)≤(x^2+y^2)*size v := by
      rw [smul_mulVec,sz_smul,r,one_pow,one_mul]
      exact pair_bound (b.symm ▸ u) v
    have g := lower v pos c R fit
    rw [w] at g
    linarith
  obtain ⟨R,fit,e⟩ := bound a v
  rw [allowance,w,z] at e
  refine ⟨⟨a,v,w,z⟩,⟨R,fit,e.antisymm (l R fit)⟩,?_⟩
  rintro _ ⟨T,F,rfl⟩
  exact l T F


theorem worst {p : ℝ} {m : ℂ} (h : ‖m‖ ≤ p) :
    ∃ Q, Data Q p m ∧ IsLeast (Errors Q) (p/2-‖m‖/4) := by
  have u := norm_nonneg m
  let x := Real.sqrt ((p+‖m‖)/4)
  let y := Real.sqrt ((p-‖m‖)/12)
  have x2 : x^2=(p+‖m‖)/4 := Real.sq_sqrt (by linarith)
  have y2 : y^2=(p-‖m‖)/12 := Real.sq_sqrt (by linarith)
  obtain ⟨d,r,f⟩ := direction_phase m
  exact ⟨_,pair_optimal h r f x2 y2⟩

theorem zero_fit {p : ℝ} {m : ℂ} (h : ‖m‖≤p) :
    ∃ Q, Data Q p m ∧ Fits Q := by
  have u := norm_nonneg m
  have l := u.trans h
  let D := Real.sqrt (3*‖m‖/2)
  let S := Real.sqrt (p+‖m‖/2)
  have d : D^2=3*‖m‖/2 := Real.sq_sqrt (by positivity)
  have r : S^2=p+‖m‖/2 := Real.sq_sqrt (by positivity)
  have i : D≤S := by nlinarith [show 0≤S by positivity]
  let x := Real.sqrt ((S+D)/2)
  let y := Real.sqrt ((S-D)/2)
  have x2 : x^2=(S+D)/2 := Real.sq_sqrt (by positivity)
  have y2 : y^2=(S-D)/2 := Real.sq_sqrt (by linarith)
  let z : Vector3 := ![⟨x,0⟩,⟨0,y⟩,0]
  have dz : dot z=D := by
    apply Complex.ext <;> simp [z,dot,Fin.sum_univ_succ,sq]
    linarith
  have sz : size z=S := by
    simp [z,size,Fin.sum_univ_succ,Complex.sq_norm,Complex.normSq_apply]
    linarith
  obtain ⟨a,j,k⟩ := direction_phase m
  have g : (line z).IsSymm := by
    rw [IsSymm]
    ext i j : 1
    exact mul_comm _ _
  refine ⟨copy a z,⟨(g.smul a).sub (isSymm_one.smul _),zero_trace a z,?_,?_⟩,fits_copy a z⟩
  · rw [power_copy,j,sz,dz,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    linarith
  rw [CopyBound.square,dz,←Complex.ofReal_pow,d]
  push_cast
  linear_combination k


end CopyBound.Gain
