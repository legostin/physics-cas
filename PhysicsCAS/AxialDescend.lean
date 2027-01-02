module

public import PhysicsCAS.AxialRoot
public import PhysicsCAS.CrossFieldMap
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1800000
@[expose] public section
noncomputable section
namespace Cross.Axial

variable {K : Type*} [Field K] [CharZero K]

/-! Remove the temporary root. If both longitudinal components
are nonzero the two original profiles obey a second-order equation,
independently of the scalar equations. -/

open Duo

variable {F : Frame K} {D E : Op K} {p q a b c d e f x y U V : K}

variable {Q : Sky K} {A B : Ray K} {L : Type*} [Field L] [CharZero L]

theorem descend {G : Frame L} {i : K →+* L} (h : Extend F G i)
    (e : Special G (Q.over i)) : Special F Q := by
  obtain ⟨u,v⟩ := e
  simp only [Euler,Sky.over,h.u,h.v] at u v
  constructor
  · unfold Euler
    apply i.injective
    simpa only [map_mul,map_pow,map_ofNat] using u
  unfold Euler
  apply i.injective
  simpa only [map_mul,map_pow,map_ofNat] using v

theorem obstruction (h : Travel F Q) (z : Even Q)
    (g : Blend Q A B x y) (i : Maxwell F A) (j : Maxwell F B)
    (ny : y≠0) (nb : A.b≠0) (ne : B.b≠0) : Special F Q := by
  by_cases a : IsSquare Q.p
  · obtain ⟨r,v⟩ := a
    exact root_obstruction h z g i j ny nb ne (p:=r) (by rw [sq,v])
  let inst : Fact (¬ IsSquare Q.p) := ⟨a⟩
  have m := Quad.extend Q.p F
  let f := Quad.inc Q.p
  have u : Even (Q.over f) := by simp only [Duo.Even,Sky.over,z.1,z.2,map_zero,and_self]
  obtain ⟨r,k⟩ := Quad.root Q.p
  apply descend m
  exact root_obstruction (m.travel h) u (Extend.blend f g) (m.maxwell i) (m.maxwell j)
    ((map_ne_zero f).mpr ny) ((map_ne_zero f).mpr nb) ((map_ne_zero f).mpr ne) k

/-- Intrinsic form of an inverse square of an affine phase.
The new phase has speed one, and the numerator is a nonzero constant
for the derivative in question. -/
def InverseSquare (D : Op K) (P : K) :=
  ∃ z t : K, z≠0 ∧ t≠0 ∧ D z=1 ∧ D t=0 ∧ P=t/z^2

theorem inverse_square (g : D p≠0) : Euler D p ↔ InverseSquare D p := by
  have n := nonzero g
  constructor
  · intro t
    unfold Euler at t
    let u := -2*p/D p
    have i : u≠0 := div_ne_zero (mul_ne_zero (by norm_num) n) g
    have h : D u=1 := by
      rw [show u = -2*p/D p by rfl,D.leibniz_div,dprod,map_neg,dn,smul_eq_mul,smul_eq_mul,smul_eq_mul]
      field_simp
      linear_combination t
    refine ⟨u,p*u^2,i,mul_ne_zero n (pow_ne_zero 2 i),h,?_,?_⟩
    · rw [dprod,dsq,h]
      unfold u
      field_simp
      ring
    field_simp
  rintro ⟨z,t,nz,_,u,v,k⟩
  have b := (eq_div_iff (pow_ne_zero 2 nz)).mp k
  have l := congrArg D b
  rw [dprod,dsq,u,v] at l
  have s : D p*z+2*p=0 := by
    apply mul_right_cancel₀ nz
    linear_combination l
  have m := congrArg D s
  rw [map_add,dprod,dprod,dn,u,map_zero] at m
  unfold Euler
  apply mul_right_cancel₀ nz
  linear_combination 2*p*m - 3*D p*s

end Cross.Axial
