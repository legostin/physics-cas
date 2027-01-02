module

public import PhysicsCAS.CrossBase
public import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1200000
@[expose] public section
noncomputable section
namespace Cross

variable {K : Type*} [Field K] [CharZero K]

/-! A quadratic extension of a differential field with commuting
derivations. Adjoining a root of a non-square does not require a
root assumption on the original profiles. -/

namespace Quad

abbrev Ext (p : K) := QuadraticAlgebra K p 0

variable (p : K) [Fact (¬ IsSquare p)]

omit [CharZero K] in
theorem nz : p≠0 := by
  intro h
  exact Fact.out (p:=¬IsSquare p) ⟨0,by rw [h,zero_mul]⟩

def drift (D : Op K) := (D p/p)/2

theorem drift_rule (D : Op K) : 2*p*drift p D=D p := by
  have i := nz p
  unfold drift
  field_simp

omit [Fact (¬ IsSquare p)] in
theorem drift_swap {D E : Op K} (g : Function.Commute D E) :
    D (drift p E)=E (drift p D) := by
  rw [drift,drift,D.leibniz_div_const _ _ (dn _ 2),E.leibniz_div_const _ _ (dn _ 2),
    log_comm D E g]

def liftAdd (D : Op K) : Ext p →+ Ext p where
  toFun z := ⟨D z.re,D z.im+drift p D*z.im⟩
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp; ring

def lift (D : Op K) : Op (Ext p) where
  toLinearMap := (liftAdd p D).toIntLinearMap
  map_one_eq_zero' := by
    change (⟨D 1,D 0+drift p D*0⟩ : Ext p)=0
    ext <;> simp
  leibniz' z w := by
    simp only [smul_eq_mul,AddMonoidHom.coe_toIntLinearMap]
    have rule (t : Ext p) :
        liftAdd p D t=⟨D t.re,D t.im+drift p D*t.im⟩ := rfl
    simp only [rule]
    ext <;> simp
    · linear_combination -z.im*w.im*drift_rule p D
    ring

theorem lift_apply (D : Op K) (x : Ext p) :
    lift p D x=⟨D x.re,D x.im+drift p D*x.im⟩ := rfl

theorem commute {D E : Op K} (j : Function.Commute D E) :
    Function.Commute (lift p D) (lift p E) := by
  intro z
  ext <;> simp [lift_apply,j z.re,j z.im,drift_swap p j]
  ring

def frame (F : Frame K) : Frame (Ext p) :=
  ⟨lift p F.u,lift p F.v,lift p F.l,lift p F.r,commute p F.uv,commute p F.ul,
    commute p F.ur,commute p F.vl,commute p F.vr,commute p F.lr⟩

abbrev inc := algebraMap K (Ext p)

theorem base (D : Op K) (t : K) : lift p D (inc p t)=inc p (D t) := by
  ext <;> simp [lift_apply,inc]

omit [CharZero K] [Fact (¬ IsSquare p)] in
theorem root : ∃ x : Ext p, x^2=inc p p := by
  refine ⟨⟨0,1⟩,?_⟩
  ext <;> simp [sq,inc]

end Quad

end Cross
