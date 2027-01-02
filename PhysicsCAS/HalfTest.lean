module

public import PhysicsCAS.HalfSpread
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option maxHeartbeats 2500000
@[expose] public section
noncomputable section
namespace CopyBound.Half
open Matrix Finset Nearest
open scoped ComplexConjugate ComplexOrder

/-! One of three small determinant tests must fail to be strictly positive.
A failure of strict improvement at all shifts forces zero spread. -/

def budget (Q : Tensor) (c : ℂ) : ℝ :=
  ‖c^3-Q.det‖^2-‖coeff Q Qᴴ‖^2-(3/2)*‖c‖^2*spread Q

theorem norm_gap (c d : ℂ) :
    (‖c^3-d‖:ℂ)^2=((‖c‖:ℂ)^2)^3+(‖d‖:ℂ)^2-(conj c)^3*d-c^3*(conj d) := by
  rw [←Complex.conj_mul',←Complex.conj_mul',←Complex.conj_mul',map_sub,map_pow]
  ring

theorem average {Q : Tensor} (tr : Q.trace=0) (c : ℂ) :
    (trial Q c).det+(trial Q (omega*c)).det+(trial Q (conj omega*c)).det=
      ↑(3*budget Q c : ℝ) := by
  let G := central Q + (‖c‖:ℂ)^2 • (1:Tensor)
  have f := cycle_three G Q Qᴴ (-conj c) (-c)
  have s : trial Q (omega*c) = G + ((conj omega*(-conj c))•Q+(omega*(-c))•Qᴴ) := by
    simp [G,trial,norm_omega]
  have t : trial Q (conj omega*c) = G + ((omega*(-conj c))•Q+(conj omega*(-c))•Qᴴ) := by
    simp [G,trial,norm_omega]
  rw [s,t,add_right_comm]
  change (G+(_ : Tensor)).det+_+_ = _
  rw [f,neg_mul_neg,Complex.conj_mul',central_mixed tr,Matrix.neg_mul,trace_neg,
      det_conjTranspose]
  have l : G.det-(‖c‖:ℂ)^2*(central Q*G).trace =
      (‖Q.det‖:ℂ)^2 - (‖coeff Q Qᴴ‖:ℂ)^2 + ((‖c‖:ℂ)^2)^3 -
         3/2*(‖c‖:ℂ)^2*↑(spread Q) := by
    unfold G
    rw [shifted_det,central_trace,central_det tr,spread_trace]
    ring
  simp only [budget,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_ofNat,
    Complex.ofReal_pow,Complex.star_def,norm_gap]
  linear_combination 3*l

theorem average_re {Q : Tensor} (tr : Q.trace=0) (c : ℂ) :
    (trial Q c).det.re+(trial Q (omega*c)).det.re+(trial Q (conj omega*c)).det.re=
      3*budget Q c := by
  simpa using congrArg Complex.re (average tr c)

theorem some_failure {Q : Tensor} (tr : Q.trace=0) {c : ℂ} (eq : c^3 = Q.det) :
    ∃ d : ℂ, d^3=Q.det ∧ ¬ (trial Q d).PosDef := by
  by_contra! h
  have a := (Complex.pos_iff.mp (h c eq).det_pos).1
  have b := (Complex.pos_iff.mp (h (omega*c) (by rw [mul_pow,omega_cube,one_mul,eq])).det_pos).1
  have e := (Complex.pos_iff.mp (h (conj omega*c)
    (by rw [mul_pow,←map_pow,omega_cube,map_one,one_mul,eq])).det_pos).1
  have k := average_re tr c
  rw [budget,eq,sub_self,norm_zero] at k
  have ns : 0≤spread Q := nonneg _
  linarith only [a,b,e,k,sq_nonneg ‖coeff Q Qᴴ‖,mul_nonneg (sq_nonneg ‖c‖) ns]

theorem budget_nonneg {Q : Tensor} (tr : Q.trace=0)
    (h : ∀ c, (trial Q c).PosSemidef) (c : ℂ) : 0≤budget Q c := by
  have a (x : ℂ) : 0≤(trial Q x).det.re := by
    by_cases e : (trial Q x).det=0
    · simp [e]
    exact (Complex.nonneg_iff.mp (((h x).posDef_iff_det_ne_zero.mpr e).det_pos.le)).1
  linarith only [a c,a (omega*c),a (conj omega*c),average_re tr c]

end CopyBound.Half
