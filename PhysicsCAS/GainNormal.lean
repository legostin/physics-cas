module

public import PhysicsCAS.GainAxes
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option maxHeartbeats 2800000
@[expose] public section
noncomputable section
namespace CopyBound.Gain
open Matrix Finset Nearest Half
open scoped ComplexConjugate

/-! Reduce any oriented diagonal frame to the normalized five parameters. -/

variable {Q : Tensor}

def PureOff (Q : Tensor) := ∀ i j, i≠j → (Q i j).re=0

theorem real_trace (t : Q.trace=0) : (Q 0 0).re+(Q 1 1).re+(Q 2 2).re=0 := by
  have a := congrArg Complex.re t
  simpa [trace,Fin.sum_univ_succ,add_assoc] using a

theorem zero_case (g : Q.IsSymm) (p : phase Q) (z : ∀ i j, (Q i j).re=0) :
    Good Q := by
  have e : (I₂ Q).re = -power Q := by
    simp only [I₂,trace,diag_apply,Matrix.mul_apply,Complex.re_sum,power,
      ←sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [g.apply i j,Complex.mul_re,z,Complex.sq_norm,Complex.normSq_apply,z]
    ring
  have h := (norm_nonneg _).trans p.le
  have a := power_zero (show power Q=0 by linarith [nonneg Q])
  rw [a]
  exact ⟨![1,0,0],by simp [size,Fin.sum_univ_succ],by simp [size,inner,power,I₂]⟩

theorem shape {x y z : ℝ} (a : x+y+z=0) (b : Ordered y z) (k : x≠0) :
    ∃ s : ℝ, 0≤s ∧ s≤1 ∧ x⁻¹*y=-(1+s)/2 ∧ x⁻¹*z=-(1-s)/2 := by
  refine ⟨(z-y)/x,?_,?_,?_,?_⟩
  · rcases b with ⟨u,v⟩|⟨u,v⟩
    · exact div_nonneg (by linarith) (by linarith)
    exact div_nonneg_of_nonpos (by linarith) (by linarith)
  · rcases b with ⟨u,v⟩|⟨u,v⟩
    · exact (div_le_iff₀ (show 0<x by rcases lt_or_gt_of_ne k with h|h <;> linarith)).mpr
        (by linarith)
    exact (div_le_iff_of_neg (show x<0 by rcases lt_or_gt_of_ne k with h|h <;> linarith)).mpr
      (by linarith)
  · field_simp
    linarith
  field_simp
  linarith

theorem as_form {s : ℝ} (g : Q.IsSymm) (t : Q.trace=0) (p : phase Q)
    (o : PureOff Q) (x : (Q 0 0).re=1) (y : (Q 1 1).re=-(1+s)/2)
    (z : (Q 2 2).re=-(1-s)/2) :
    ∃ r a b c, Q=form s r a b c := by
  have u : (Q 0 0).im + ((Q 1 1).im+(Q 2 2).im)=0 := by
    simpa [trace,Fin.sum_univ_succ] using congrArg Complex.im t
  unfold PureOff at o
  have d := phase_im p
  have j : 2*(Q 0 0).im-(1+s)*(Q 1 1).im-(1-s)*(Q 2 2).im=0 := by
    simp (disch:=decide) [I₂,trace,Fin.sum_univ_succ,Matrix.mul_apply,o,x,y,z] at d
    linear_combination d
  let r := ((Q 2 2).im-(Q 1 1).im)/3
  have l : (Q 0 0).im= -r*s := by unfold r;linear_combination (u+j)/3
  have m : (Q 1 1).im= r*(s-3)/2 := by unfold r;linear_combination (2*u-j)/6
  have n : (Q 2 2).im= r*(s+3)/2 := by unfold r;linear_combination (2*u-j)/6
  refine ⟨r,(Q 1 2).im,(Q 0 2).im,(Q 0 1).im,?_⟩
  ext i k : 1
  fin_cases i <;> fin_cases k <;> apply Complex.ext <;>
    simp (disch:=decide) [form,x,y,z,l,m,n,o,g.apply 0 1,g.apply 0 2,g.apply 1 2]


theorem ordered_good (g : Q.IsSymm) (t : Q.trace=0) (p : phase Q)
    (o : PureOff Q) (d : Ordered (Q 1 1).re (Q 2 2).re) : Good Q := by
  have h := real_trace t
  by_cases e : (Q 0 0).re=0
  · apply zero_case g p
    intro i j
    by_cases b : i=j
    · subst j
      rcases d with ⟨a,c⟩|⟨a,c⟩ <;> fin_cases i <;> dsimp <;> linarith
    exact o i j b
  obtain ⟨s,b,l,y,z⟩ := shape h d e
  let x := (Q 0 0).re⁻¹
  let V := (x:ℂ)•Q
  have m : ∀ i j, (V i j).re=x*(Q i j).re := by
    intro i j
    simp [V]
  have v : phase V := phase_scale p x
  have k : PureOff V := by
    intro i j n
    rw [m,o i j n,mul_zero]
  have a : (V 0 0).re=1 := by rw [m]; exact inv_mul_cancel₀ e
  obtain ⟨r,A,B,C,f⟩ := as_form (s:=s) (Q:=V) (g.smul _) (by simp [V,t]) v k a
    (by rw [m];exact y) (by rw [m];exact z)
  apply unscale (d:=(x:ℂ)) (by simp [x,e])
  change Good V
  rw [f] at v ⊢
  exact form_good b l v

theorem oriented (g : Q.IsSymm) (t : Q.trace=0) (p : phase Q) : Good Q := by
  obtain ⟨U,e,f,s,x,y⟩ := axes g
  apply unturn e f
  exact ordered_good s ((turn_trace e Q).trans t) (by rw [phase,turn_second e];exact p) x y

theorem good (g : Q.IsSymm) (t : Q.trace=0) : Good Q := by
  obtain ⟨d,n,p⟩ := orient Q
  exact unscale n (oriented (g.smul _) (by simp [t]) p)


end CopyBound.Gain
