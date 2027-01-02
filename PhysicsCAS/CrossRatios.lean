module

public import PhysicsCAS.CrossBase
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1200000
@[expose] public section
noncomputable section
namespace Cross

variable {K : Type*} [Field K] [CharZero K]

/-! A varying constant coefficient of a monic quartic forces
coprimality and prevents either quadratic from having a double root.
It also fixes the directions of the factors in every silent variable. -/

structure Monic (Q : Sky K) (x y z w : K) : Prop where
  k : x+z = Q.k/Q.p
  m : y+w+4*x*z = Q.m/Q.p
  n : x*w+y*z = Q.n/Q.p
  q : y*w = Q.q/Q.p

variable {F : Frame K} {Q : Sky K} {A B : Ray K} {s x y z w : K}

theorem Match.monic (h : Travel F Q) (g : Match Q A B s) :
    Monic Q (A.b/A.a) (A.c/A.a) (B.b/B.a) (B.c/B.a) := by
  obtain ⟨a,b,_,_⟩ := g.ray h
  have p := h.p
  have sc := g.nz
  constructor
  · field_simp
    linear_combination Q.p * g.k - Q.k * g.p
  · field_simp
    linear_combination Q.p * g.m - Q.m * g.p
  · field_simp
    linear_combination Q.p * g.n - Q.n * g.p
  · field_simp
    linear_combination Q.p * g.q - Q.q * g.p

omit [CharZero K] in
theorem Monic.swap (f : Monic Q x y z w) : Monic Q z w x y := by
  constructor
  · rw [←f.k]; ring
  · rw [←f.m]; ring
  · rw [←f.n]; ring
  · rw [←f.q]; ring

structure Still (D : Op K) (Q : Sky K) : Prop where
  p : D Q.p=0
  k : D Q.k=0
  m : D Q.m=0
  n : D Q.n=0

theorem Travel.still (h : Travel F Q) : Still F.v Q :=
  ⟨h.vp,h.k.v,h.m.v,h.n.v⟩

theorem Travel.varies (h : Travel F Q) : F.v (Q.q/Q.p) ≠ 0 := by
  rw [F.v.leibniz_div_const _ _ h.vp,smul_eq_mul]
  exact mul_ne_zero (inv_ne_zero h.p) h.other

variable {D : Op K}

theorem Monic.rates (f : Monic Q x y z w) (h : Still D Q) :
    D z = -D x ∧ D w = 4*(x-z)*D x-D y ∧
    (w-y+4*x*(x-z))*D x=(x-z)*D y ∧
    D (Q.q/Q.p) = 4*y*(x-z)*D x+(w-y)*D y := by
  have a := ddiv D h.k h.p
  have b := ddiv D h.m h.p
  have c := ddiv D h.n h.p
  rw [←f.k,map_add] at a
  rw [←f.m] at b
  rw [←f.n] at c
  simp only [map_add,dprod,dn] at b c
  have e : D z = -D x := by linear_combination a
  have g : D w = 4*(x-z)*D x-D y := by linear_combination b - 4*x*a
  refine ⟨e,g,?_,?_⟩
  · linear_combination c - y*a - x*g
  rw [←f.q,dprod,g]
  ring

theorem Monic.simple (f : Monic Q x y z w) (h : Travel F Q) : y-x^2 ≠ 0 := by
  rintro d
  have e := sub_eq_zero.mp d
  obtain ⟨_,_,g,j⟩ := f.rates h.still
  apply h.varies
  rw [e,dsq] at g j
  linear_combination j + 2*x*g

theorem Monic.determinant (f : Monic Q x y z w) (h : Travel F Q) :
    (w-y+4*x*(x-z))*(w-y)+4*y*(x-z)^2 ≠ 0 := by
  obtain ⟨_,_,g,j⟩ := f.rates h.still
  intro d
  have t : x-z=0 := by
    refine (mul_eq_zero.mp (show (x-z)*F.v (Q.q/Q.p)=0 by
      linear_combination (x-z)*j - (w-y)*g + F.v x*d)).resolve_right h.varies
  rw [t] at d j
  have e : w-y=0 := by
    simpa using d
  apply h.varies
  rw [j,e]
  ring

theorem Monic.inherit (f : Monic Q x y z w) (h : Travel F Q)
    (r : Still D Q) (s : D Q.q=0) : D x=0 ∧ D y=0 := by
  obtain ⟨_,_,g,j⟩ := f.rates r
  rw [ddiv D s r.p] at j
  constructor
  · apply (mul_eq_zero.mp (show ((w-y+4*x*(x-z))*(w-y)+4*y*(x-z)^2)*D x=0 by
      linear_combination (w-y)*g - (x-z)*j)).resolve_left (f.determinant h)
  apply (mul_eq_zero.mp (show ((w-y+4*x*(x-z))*(w-y)+4*y*(x-z)^2)*D y=0 by
    linear_combination -(w-y+4*x*(x-z))*j - 4*y*(x-z)*g)).resolve_left (f.determinant h)

theorem Monic.left (f : Monic Q x y z w) (h : Travel F Q) :
    F.l x=0 ∧ F.l y=0 :=
  f.inherit h ⟨h.lp,h.k.l,h.m.l,h.n.l⟩ h.lq

theorem Monic.right (f : Monic Q x y z w) (h : Travel F Q) :
    F.r x=0 ∧ F.r y=0 :=
  f.inherit h ⟨h.rp,h.k.r,h.m.r,h.n.r⟩ h.rq

end Cross
