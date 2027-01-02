module

public import PhysicsCAS.Half
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option maxHeartbeats 2500000
@[expose] public section
noncomputable section
namespace CopyBound.Half
open Matrix Finset Nearest
open scoped ComplexConjugate ComplexOrder

/-! A fourth-order trace identity separates the two reasons for nonzero
spread. Work over complex matrices without a spectral theorem. -/

theorem fourth {X : Tensor} (t : X.trace=0) :
    (X*X*X*X).trace=(X*X).trace^2/2 := by
  have d := X.adjugate_mul
  rw [adj_formula X,t,zero_smul,sub_zero,adj_trace,t] at d
  have h := congrArg (fun (B : Tensor) => (B*X).trace) d
  simp only [Matrix.add_mul,Matrix.smul_mul,one_mul,trace_add,trace_smul,
    smul_eq_mul,t] at h
  linear_combination h

theorem rotate (X Y U V : Tensor) :
    (X*Y*U*V).trace = (V*X*Y*U).trace := by
  rw [trace_mul_comm (X*Y*U)]
  simp only [Matrix.mul_assoc]

theorem fourth_sum (X Y : Tensor) :
    ((X+Y)*(X+Y)*(X+Y)*(X+Y)).trace+((X-Y)*(X-Y)*(X-Y)*(X-Y)).trace=
      2*(X*X*X*X).trace+2*(Y*Y*Y*Y).trace+8*(X*X*Y*Y).trace+4*(X*Y*X*Y).trace := by
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,trace_add,trace_sub]
  rw [rotate Y X X Y,rotate Y Y X X,rotate X Y Y X,rotate Y X Y X]
  ring

theorem polar_fourth {X Y : Tensor} (x : X.trace=0) (y : Y.trace=0) :
    4*(X*X*Y*Y).trace+2*(X*Y*X*Y).trace =
    (X*X).trace*(Y*Y).trace+2*(X*Y).trace^2 := by
  have e := fourth_sum X Y
  rw [fourth x,fourth y,fourth (X:=X+Y) (by simp [x,y]),
    fourth (X:=X-Y) (by simp [x,y])] at e
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,
    trace_add,trace_sub,trace_mul_comm Y X] at e
  linear_combination -e/2

theorem fourth_form {X Y : Tensor} (x : X.trace=0) (y : Y.trace=0) :
    let p := (X*Y).trace
    let H := p • (1:Tensor)-(X*Y+Y*X)
    let R := X*Y-Y*X
    3*(H*H).trace-p^2=2*(X*X).trace*(Y*Y).trace+(R*R).trace := by
  dsimp only
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.sub_mul,Matrix.mul_sub,trace_add,trace_sub,
    Matrix.mul_smul,Matrix.smul_mul,one_mul,mul_one,trace_smul,smul_eq_mul,trace_one,
    Fintype.card_fin,Nat.cast_ofNat,trace_mul_comm Y X,←Matrix.mul_assoc]
  rw [rotate Y X X Y,rotate Y Y X X,rotate X Y Y X,rotate Y X Y X]
  linear_combination 2*polar_fourth x y

theorem power_zero_matrix : power (0:Tensor)=0 := by simp [power]

def commutator (Q : Tensor) := Q*Qᴴ-Qᴴ*Q

theorem spread_split {Q : Tensor} (t : Q.trace=0) :
    3*spread Q = 2*‖I₂ Q‖^2 + power (commutator Q) := by
  have a : commutator Q=(commutator Q)ᴴ := by simp [commutator]
  have u : (Qᴴ*Qᴴ).trace=conj (I₂ Q) := by
    rw [I₂,←conjTranspose_mul,trace_conjTranspose]
    rfl
  have v := fourth_form t (show Qᴴ.trace=0 by simp [t])
  apply Complex.ofReal_injective
  push_cast
  rw [spread_trace,pow_trace (commutator Q),a.symm,←Complex.mul_conj',←u]
  unfold central commutator I₂
  rw [pow_trace Q]
  dsimp only at v
  linear_combination v

theorem round_iff {Q : Tensor} (t : Q.trace=0) :
    IsRound Q ↔ I₂ Q=0 ∧ Q*Qᴴ=Qᴴ*Q := by
  constructor
  · intro q
    have m : Q*Qᴴ=Qᴴ*Q := by
      by_cases p : power Q=0
      · rw [power_zero p]
        simp
      have n : Q.det≠0 := by
        have e := congrArg det q
        rw [det_mul,det_smul,Fintype.card_fin,det_one,mul_one] at e
        intro k
        rw [k,mul_zero] at e
        exact (pow_ne_zero 3 (div_ne_zero
          (by exact_mod_cast p : (power Q:ℂ)≠0) (by norm_num))) e.symm
      have c := congrArg (fun A : Tensor => Q*A) q
      have a : Q*Qᴴ*Q = ((power Q:ℂ)/3)•Q := by
        simp only [Matrix.mul_smul,mul_one,←Matrix.mul_assoc] at c
        exact c
      rw [q]
      apply (smul_right_injective _ n)
      calc
        _ = (Q*Qᴴ*Q)*Q.adjugate := by
          rw [Matrix.mul_assoc (Q*Qᴴ),mul_adjugate,Matrix.mul_smul,mul_one]
        _ = _ := by rw [a,Matrix.smul_mul,mul_adjugate,smul_comm]
    have k : centered Q=0 := by
      rw [centered,central,m,q]
      ext i j : 1
      simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.zero_apply]
      ring
    have f := spread_split t
    rw [spread,k,power_zero_matrix] at f
    exact ⟨norm_eq_zero.mp (by nlinarith [nonneg (commutator Q)]),m⟩
  rintro ⟨q,m⟩
  have f := spread_split t
  rw [q,norm_zero,commutator,m,sub_self,power_zero_matrix] at f
  have k : centered Q=0 := power_zero (show spread Q=0 by linarith)
  have h := balanced k
  rw [m] at h
  unfold IsRound
  ext i j : 1
  have r := congrArg (fun A : Tensor => A i j) h
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at r ⊢
  linear_combination r/2

theorem equality_test {Q : Tensor} (s : Q.IsSymm) (t : Q.trace=0) :
    IsLeast (Errors Q) (power Q/2) ↔ I₂ Q=0 ∧ Q*Qᴴ=Qᴴ*Q :=
  (equality s t).trans (round_iff t)


open Complex (I)

def small : Tensor := !![I,-1,-1-I; -1,-I,-1+I; -1-I,-1+I,0]

theorem integer_extreme :
    small.IsSymm ∧ small.trace=0 ∧ power small=12 ∧ IsLeast (Errors small) 6 ∧
    power (small-copy (-1) (fun _ => 1))=6 := by
  have s : small.IsSymm := by
    unfold Matrix.IsSymm
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [small]
  have t : small.trace=0 := by simp [trace,small,Fin.sum_univ_succ]
  have p : power small=12 := by
    norm_num [power,small,Fin.sum_univ_succ,Complex.sq_norm,Complex.normSq_apply]
  refine ⟨s,t,p,?_,?_⟩
  · rw [show (6:ℝ)=power small/2 by rw [p]; norm_num,equality s t,IsRound,p]
    ext i j : 1
    fin_cases i <;> fin_cases j <;>
      norm_num [small,Matrix.mul_apply,Fin.sum_univ_succ,Complex.ext_iff]
  · norm_num [power,small,Fin.sum_univ_succ,Complex.sq_norm,Complex.normSq_apply,
      copy,line,shift,dot,Complex.div_re,Complex.div_im]

theorem below_half {Q : Tensor} (s : Q.IsSymm) (t : Q.trace=0) (h : I₂ Q≠0) :
    ∃ R, Fits R ∧ power (Q-R)<power Q/2 :=
  (strict_iff s t).mpr fun x => h ((round_iff t).mp x).1

/-- Export the trace criterion, its quantitative identity and an integer
benchmark with a concrete minimizer in one kernel check. -/
theorem trace_certificate :
    (∀ Q : Tensor, Q.trace=0 → 3*spread Q=2*‖I₂ Q‖^2+power (commutator Q)) ∧
    (∀ Q : Tensor, Q.IsSymm → Q.trace=0 →
      (IsLeast (Errors Q) (power Q/2) ↔ I₂ Q=0 ∧ Q*Qᴴ=Qᴴ*Q)) ∧
    (∀ Q : Tensor, Q.IsSymm → Q.trace=0 → I₂ Q≠0 →
      ∃ R, Fits R ∧ power (Q-R)<power Q/2) ∧
    (small.IsSymm ∧ small.trace=0 ∧ power small=12 ∧ IsLeast (Errors small) 6 ∧
      power (small-copy (-1) (fun _ => 1))=6) :=
  ⟨fun _ => spread_split,fun _ => equality_test,fun _ => below_half,integer_extreme⟩


end CopyBound.Half
