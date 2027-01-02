module

public import PhysicsCAS.Copies
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option maxHeartbeats 2500000
@[expose] public section
noncomputable section
namespace CopyBound.Half
open Matrix Finset Nearest
open scoped ComplexConjugate ComplexOrder

/-! Polarization of the adjugate in dimension three. The identities do not
need symmetry or invertibility. -/

def mixedAdj (X Y : Tensor) := (X+Y).adjugate-X.adjugate-Y.adjugate

def coeff (X Y : Tensor) := (X.adjugate*Y).trace

theorem det_pair (X Y : Tensor) (a b : ℂ) :
    (a•X+b•Y).det = a^3*X.det+a^2*b*coeff X Y+a*b^2*coeff Y X+b^3*Y.det := by
  simp only [coeff,trace,diag_apply,Matrix.mul_apply]
  simp [det_fin_three,adjugate_fin_three,Fin.sum_univ_succ]
  ring

theorem det_plus (X Y : Tensor) :
    (X+Y).det=X.det+coeff X Y+coeff Y X+Y.det := by simpa using det_pair X Y 1 1

theorem det_minus (X Y : Tensor) :
    (X-Y).det=X.det-coeff X Y+coeff Y X-Y.det := by
  simpa [sub_eq_add_neg,show (-1:ℂ)^3=-1 by norm_num] using det_pair X Y 1 (-1)

theorem adj_pair (X Y : Tensor) (a b : ℂ) :
    (a•X+b•Y).adjugate=a^2•X.adjugate+(a*b)•mixedAdj X Y+b^2•Y.adjugate := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [mixedAdj,adjugate_fin_three] <;> ring

theorem adj_difference (X Y : Tensor) :
    (X+Y).adjugate-(X-Y).adjugate=(2:ℂ)•mixedAdj X Y := by
  have h := adj_pair X Y 1 (-1)
  norm_num [←sub_eq_add_neg] at h
  rw [h,mixedAdj,two_smul]
  abel

theorem adj_det (X : Tensor) : X.adjugate.det=X.det^2 := by
  rw [det_adjugate,Fintype.card_fin]

theorem adj_coeff (X Y : Tensor) :
    coeff X.adjugate Y.adjugate=X.det * coeff Y X := by
  rw [coeff,adjugate_adjugate',Fintype.card_fin]
  change ((X.det^1 • X) * Y.adjugate).trace = _
  rw [pow_one,Matrix.smul_mul,trace_smul,smul_eq_mul,trace_mul_comm,coeff]

theorem mixed_det (X Y : Tensor) :
    (mixedAdj X Y).det=coeff X Y*coeff Y X-X.det*Y.det := by
  let U := X+Y
  let V := X-Y
  have add : U+V=(2:ℂ)•X := by unfold U V; rw [two_smul]; abel
  have sub : U-V=(2:ℂ)•Y := by unfold U V; rw [two_smul]; abel
  have up : U.det=X.det+coeff X Y+coeff Y X+Y.det := det_plus _ _
  have vp : V.det=X.det-coeff X Y+coeff Y X-Y.det := det_minus _ _
  have f := det_plus U V
  have g := det_minus U V
  rw [add,det_smul,Fintype.card_fin,up,vp] at f
  rw [sub,det_smul,Fintype.card_fin,up,vp] at g
  have uv : coeff U V=3*X.det+coeff X Y-coeff Y X-3*Y.det := by
    linear_combination -f/2 + g/2
  have vu : coeff V U=3*X.det-coeff X Y-coeff Y X+3*Y.det := by
    linear_combination -f/2 - g/2
  have eq : U.adjugate-V.adjugate=(2:ℂ)•mixedAdj X Y := adj_difference X Y
  have z := det_minus U.adjugate V.adjugate
  rw [eq,det_smul,Fintype.card_fin,adj_det,adj_det,adj_coeff,adj_coeff,up,vp,uv,vu] at z
  linear_combination z/8

theorem adj_trace (X : Tensor) :
    (X.adjugate).trace = (X.trace^2-(X*X).trace)/2 := by
  simp [trace,adjugate_fin_three,Matrix.mul_apply,Fin.sum_univ_succ]
  ring

theorem adj_formula (X : Tensor) :
    X.adjugate = X*X-X.trace•X+X.adjugate.trace•(1:Tensor) := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [trace,adjugate_fin_three,Matrix.mul_apply,Fin.sum_univ_succ] <;> ring

theorem mixed_traceless {X Y : Tensor} (hx : X.trace=0) (hy : Y.trace=0) :
    mixedAdj X Y = X*Y+Y*X-(X*Y).trace•(1:Tensor) := by
  unfold mixedAdj
  rw [adj_formula (X+Y),adj_formula X,adj_formula Y]
  simp only [adj_trace,trace_add,Matrix.add_mul,Matrix.mul_add,trace_mul_comm Y X,hx,hy,
    zero_add,zero_smul,sub_zero]
  ext i j : 1
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

end CopyBound.Half
