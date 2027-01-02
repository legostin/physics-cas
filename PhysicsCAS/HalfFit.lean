module

public import PhysicsCAS.HalfTrace
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option maxHeartbeats 2500000
@[expose] public section
noncomputable section
namespace CopyBound.Half
open Matrix Finset Nearest
open scoped ComplexConjugate ComplexOrder

/-! Lift the recovered nine coefficients to all trace-free inputs. -/

def moved (Q : Tensor) (c : ℂ) (k : ℝ) :=
  central Q + (((‖c‖:ℂ)^2 + ((1-2*k)*power Q : ℝ)) • (1:Tensor)) + ((-conj c) • Q + (-c) • Qᴴ)

def delta (p v t k : ℝ) : ℝ :=
  (1-2*k)*(12*k^2-18*k+7)/3*p^3 + (2*k-1)/2*p*v +
  2*(2*k-1)*(3*k-2)*t*p^2 - 3*(2*k-1)*t^2*p

def score (Q : Tensor) (c : ℂ) (k : ℝ) :=
  budget Q c + delta (power Q) (spread Q) (‖c‖^2) k

def lost (Q : Tensor) (c : ℂ) (k : ℝ) :=
  (‖c‖^2)^3 + ‖Q.det‖^2 - ‖coeff Q Qᴴ‖^2 - (3/2)*‖c‖^2*spread Q +
    delta (power Q) (spread Q) (‖c‖^2) k

def base (Q : Tensor) (c : ℂ) (k : ℝ) :=
  central Q + (((‖c‖:ℂ)^2 + ((1-2*k)*power Q : ℝ)) • (1:Tensor))

variable {Q : Tensor}

theorem base_invariant (Q : Tensor) (c u : ℂ) (k : ℝ) (h : ‖u‖=1) :
    moved Q (u*c) k = base Q c k + ((conj u * (-conj c))•Q+(u*(-c))•Qᴴ) := by
  simp [base,moved,h]

theorem common (tr : Q.trace=0) (c : ℂ) (k : ℝ) :
    (base Q c k).det-(‖c‖:ℂ)^2*(central Q*base Q c k).trace =
      (lost Q c k : ℂ) := by
  let w := (‖c‖:ℂ)^2 + ↑((1-2*k)*power Q)
  have a := shifted_det (central Q) w
  rw [central_trace,central_det tr] at a
  have h : (central Q*(central Q+w•(1:Tensor))).trace =
      (central Q*central Q).trace + w*power Q := by
    rw [Matrix.mul_add,Matrix.mul_smul,mul_one,trace_add,trace_smul,smul_eq_mul,central_trace]
  rw [h] at a
  change _ - _ * (central Q*(central Q+w•(1:Tensor))).trace = _
  rw [h,lost,delta]
  unfold base
  unfold w at a
  push_cast at a ⊢
  rw [spread_trace]
  unfold w
  push_cast
  linear_combination a

theorem learned_three (tr : Q.trace=0) (c : ℂ) (k : ℝ) :
    (moved Q c k).det + (moved Q (omega*c) k).det +
      (moved Q (conj omega*c) k).det = ↑(3*score Q c k : ℝ) := by
  let G := base Q c k
  have f := cycle_three G Q Qᴴ (-conj c) (-c)
  rw [base_invariant Q c omega k norm_omega,base_invariant Q c (conj omega) k
    (by simp [norm_omega]),starRingEnd_self_apply,add_right_comm]
  change (G+(_ : Tensor)).det+_+_ = _
  rw [f,neg_mul_neg,mul_comm (conj c) c,Complex.mul_conj',central_mixed tr,Matrix.neg_mul,trace_neg,
      det_conjTranspose]
  have a := common tr c k
  unfold lost at a
  simp only [score,budget,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sub,
    Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_pow,Complex.star_def,norm_gap] at a ⊢
  unfold G
  linear_combination 3*a

open Complex (I)

theorem cycle_two (G X Y : Tensor) (a b : ℂ) :
    (G+(a•X+b•Y)).det+(G+((-a)•X+(-b)•Y)).det =
      2*(G.det+a*b*(mixedAdj X Y*G).trace+a^2*coeff X G+b^2*coeff Y G) := by
  rw [triple,triple]
  ring

theorem learned_four (tr : Q.trace=0) (c : ℂ) (k : ℝ) :
    (moved Q c k).det + (moved Q (-c) k).det +
    ((moved Q (I*c) k).det + (moved Q (-(I*c)) k).det) = ↑(4*lost Q c k : ℝ) := by
  let G := base Q c k
  have v (u : ℂ) (h : ‖u‖=1) :
      (moved Q (u*c) k).det+(moved Q (-(u*c)) k).det =
      2*(G.det+((conj u)*(-conj c))*(u*(-c))*(mixedAdj Q Qᴴ*G).trace+
        ((conj u)*(-conj c))^2*coeff Q G+(u*(-c))^2*coeff Qᴴ G) := by
    rw [←neg_mul,base_invariant Q c u k h,base_invariant Q c (-u) k (by simpa using h)]
    simp only [map_neg,neg_mul]
    exact cycle_two G Q Qᴴ (conj u * (-conj c)) (u*(-c))
  have a := v 1 norm_one
  have b := v I Complex.norm_I
  simp only [one_mul,map_one,neg_mul_neg,Complex.conj_mul'] at a
  rw [Complex.conj_I] at b
  simp only [mul_pow,neg_sq,Complex.I_sq] at b
  rw [show -I * -conj c * (I * -c) = (‖c‖:ℂ)^2 by
    rw [←Complex.conj_mul']; linear_combination -(conj c*c)*Complex.I_sq] at b
  rw [a,b,central_mixed tr,Matrix.neg_mul,trace_neg]
  unfold G
  push_cast
  linear_combination 4*common tr c k

theorem specialize (Q : Tensor) (c : ℂ) : score Q c (1/2) = budget Q c := by
  unfold score delta
  ring

theorem extreme_misses (c : ℂ) : 0 < lost extreme c (1/2) := by
  have e : extreme.det=1 := by
    simp [extreme,Matrix.det_fin_three,omega_conj]
  have j : spread extreme=0 := by
    obtain ⟨s,t,p,b⟩ := sharp
    rw [←p,equality s t,round_iff t] at b
    have a := spread_split t
    rw [b.1,norm_zero,commutator,b.2,sub_self] at a
    simp [power] at a
    linarith
  have u : coeff extreme extremeᴴ=0 := by
    have a : extreme*extremeᴴ=(1:Tensor) := by
      ext i l : 1
      fin_cases i <;> fin_cases l <;>
        norm_num [extreme,Matrix.mul_apply,Fin.sum_univ_succ,omega_conj,
          show conj omega*omega=1 by rw [mul_comm,omega_conj]]
    rw [coeff,adj_formula,sharp.2.1,zero_smul,sub_zero,Matrix.add_mul,Matrix.mul_assoc,
        a,mul_one,trace_add,sharp.2.1,Matrix.smul_mul,one_mul,trace_smul,trace_conjTranspose,
        sharp.2.1]
    simp
  rw [lost,j,u,e,norm_zero,norm_one,delta]
  nlinarith [show 0≤(‖c‖^2)^3 by positivity]


theorem moved_form (Q : Tensor) (c : ℂ) (k : ℝ) :
    moved Q c k = trial Q c + (((1-2*k)*power Q : ℝ):ℂ) • (1:Tensor) := by
  rw [moved,trial,add_smul]
  abel

theorem score_gain (s : Q.IsSymm) (t : Q.trace=0) {c : ℂ} {k : ℝ} (h : score Q c k ≤ 0) :
    ∃ R, Fits R ∧ power (Q-R)≤k*power Q := by
  by_contra! missing
  have strict (d : ℂ) (x : Vector3) (hx : x≠0) :
      size (shifted Q (d/2) *ᵥ x) < ((1-k)*power Q+3*‖d/2‖^2)*size x := by
    obtain ⟨R,f,u⟩ := improve t (d/2) hx (shift_symm s _)
    have v := (missing R f).trans_le u
    have a := (div_lt_iff₀ (sz_pos hx)).mp (lt_sub_comm.mp v)
    linarith
  have pos (d : ℂ) : (moved Q d k).PosDef := by
    rw [moved_form]
    refine posDef_iff_dotProduct_mulVec.mpr ⟨by simp [Matrix.IsHermitian,trial_star],fun x hx => ?_⟩
    rw [add_mulVec,dotProduct_add,trial_eval s,smul_mulVec,one_mulVec,
      dotProduct_smul,smul_eq_mul,sz_dot,←Complex.ofReal_mul,←Complex.ofReal_add]
    refine Complex.pos_iff.mpr ⟨?_,rfl⟩
    rw [Complex.ofReal_re]
    have l := strict d (star x) (by simpa using hx)
    rw [sz_star] at l
    linarith only [strict d x hx,l]
  have p (d : ℂ) := (Complex.pos_iff.mp (pos d).det_pos).1
  have a := congrArg Complex.re (learned_three t c k)
  simp only [Complex.add_re,Complex.ofReal_re] at a
  linarith only [p c,p (omega*c),p (conj omega*c),a,h]

theorem fit_certificate :
    (∀ Q : Tensor, Q.trace=0 → ∀ c : ℂ, ∀ k : ℝ,
      (moved Q c k).det + (moved Q (omega*c) k).det +
        (moved Q (conj omega*c) k).det = ↑(3*score Q c k : ℝ)) ∧
    (∀ Q : Tensor, Q.trace=0 → ∀ c : ℂ, ∀ k : ℝ,
      (moved Q c k).det + (moved Q (-c) k).det +
        ((moved Q (I*c) k).det + (moved Q (-(I*c)) k).det) = ↑(4*lost Q c k : ℝ)) ∧
    (∀ Q : Tensor, Q.IsSymm → Q.trace=0 → ∀ c : ℂ, ∀ k : ℝ, score Q c k ≤ 0 →
      ∃ R, Fits R ∧ power (Q-R)≤k*power Q) ∧
    (∀ Q : Tensor, ∀ c : ℂ, score Q c (1/2)=budget Q c) ∧
    (∀ c : ℂ, 0 < lost extreme c (1/2)) :=
  ⟨fun _ => learned_three,fun _ => learned_four,
    fun _ s t _ _ => score_gain s t,specialize,extreme_misses⟩


end CopyBound.Half
