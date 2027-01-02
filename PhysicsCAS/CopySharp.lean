module

public import PhysicsCAS.CopyBound

/-! Attainment by aligned real fields and inversion of the sharp envelope. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace CopyBound
open Set

variable {s r t ρ : ℝ}

theorem loss_norm (s u v c : ℝ) :
    ‖field u v c ^ 2 + ↑(s^2)‖^2=loss s (u-v) (2*c) := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [sq,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,field,loss]
  ring

theorem aligned (s e b : ℝ) : Gram (e^2) (b^2) (e*b) ∧
    loss s (e^2-b^2) (2*(e*b)) = (s^2-(e^2+b^2)^2)^2+4*s^2*(e^2-b^2)^2 := by
  refine ⟨⟨sq_nonneg _,sq_nonneg _,le_of_eq (by ring)⟩,?_⟩
  rw [loss_eq]
  ring

theorem attain (hs : 0≤s) (hr : 0≤r) (one : r≤1) :
    ∃ e b : ℝ, 0≤b ∧ b≤e ∧ b^2=floorAt r*s ∧ e^2+b^2=r*s ∧
      loss s (e^2-b^2) (2*(e*b)) = budget r*s^4 := by
  let B := floorAt r*s
  let A := r*s-B
  have bn : 0≤B := mul_nonneg (floor_bounds hr one).1 hs
  have ba : B≤A := by
    have ab : 2*floorAt r ≤ r := by
      unfold floorAt
      have : r^2≤1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this hr]
    have : 2*B ≤ r*s := by unfold B; nlinarith [mul_le_mul_of_nonneg_right ab hs]
    exact le_sub_iff_add_le.mpr (by linarith only [this])
  refine ⟨√A,√B,Real.sqrt_nonneg _,Real.sqrt_le_sqrt ba,Real.sq_sqrt bn,?_,?_⟩
  · rw [Real.sq_sqrt bn,Real.sq_sqrt (bn.trans ba)]
    exact sub_add_cancel _ _
  rw [(aligned ..).2,Real.sq_sqrt bn,Real.sq_sqrt (bn.trans ba)]
  rw [show A+B=r*s from sub_add_cancel _ _,show A-B=r*s-2*floorAt r*s by
    unfold A B; ring]
  exact sub_eq_zero.mp ((envelope s r (r*s)).trans (by ring))

theorem sharp (hs : 0<s) (hr : 0≤r) (one : r≤1) (d : ℝ) :
    (∀ u v c : ℝ, Gram u v c → loss s (u-v) (2*c) ≤ budget r*s^4 →
      d ≤ u ∧ d ≤ v) ↔ d ≤ floorAt r*s := by
  constructor
  · intro all
    obtain ⟨e,b,_,_,val,_,fit⟩ := attain hs.le hr one
    exact (all _ _ _ (aligned s e b).1 fit.le).2.trans_eq val
  · intro l u v c g h
    have ok := both g hs hr one h
    exact ⟨l.trans ok.1,l.trans ok.2⟩

theorem budget_anti : StrictAntiOn budget (Icc 0 1) := by
  intro r hr t ht rt
  have n : 0≤t := ht.1
  have sq : t^2≤1 := by nlinarith [ht.2]
  have sqr : r^2<t^2 := by nlinarith [hr.1]
  rw [←sub_pos,show budget r-budget t =
    (t^2-r^2)*((1-r^2)*(1+r^2)+(r^2+t^2)*(1-t^2)) by unfold budget; ring]
  have a : 0<1-r^2 := by linarith
  have b : 0≤1-t^2 := by linarith
  exact mul_pos (sub_pos.mpr sqr) (by positivity)

theorem floor_mono : StrictMonoOn floorAt (Icc 0 1) := by
  intro r hr t ht rt
  unfold floorAt
  have l : r^2 ≤ t^2 := by nlinarith [hr.1]
  nlinarith [mul_le_mul_of_nonneg_left l hr.1,mul_lt_mul_of_pos_right rt
    (by positivity : 0<1+t^2)]

theorem parameter (lo : 0≤ρ) (hi : ρ≤1) :
    ∃! r : ℝ, r∈Icc 0 1 ∧ budget r=ρ^2 := by
  have h : ρ^2∈Icc (budget 1) (budget 0) := by
    norm_num [budget,abs_of_nonneg lo]
    constructor <;> nlinarith
  have con : Continuous budget := by unfold budget; fun_prop
  obtain ⟨r,hr,e⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ)≤1) con.continuousOn h
  exact ⟨r,⟨hr,e⟩,fun x a => budget_anti.injOn a.1 hr (a.2.trans e.symm)⟩

end CopyBound
