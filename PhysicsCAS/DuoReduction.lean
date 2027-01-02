module

public import PhysicsCAS.DuoFactor
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 2000000
@[expose] public section
noncomputable section
namespace Cross.Duo

variable {K : Type*} [Field K] [CharZero K]

namespace Ratio

/-! Derive the rational two-coordinate map, including the
possibility that one of the two extreme amplitudes vanishes. -/

variable {D E : Op K} {p q k l m z t a c : K}

theorem offset_lock (e : offset k l m t=0) (i : D k=0) (j : D l=0) (w : D m=0) :
    D t=0 := by
  by_contra n
  have a := congrArg D e
  unfold offset at a
  simp only [dprod,dn,dsq,map_zero,map_add,map_neg,i,j,w] at a
  have g : m=4*t := by
    apply mul_right_cancel₀ n
    linear_combination -a
  have b := congrArg D g
  rw [w,dprod,dn] at b
  exact n (by linear_combination -b/4)

theorem nonvanishing (e : offset k l m t=0) (i : D k=0) (j : D l=0)
    (w : D m=0) (n : t≠0) (r : D p≠0) (f : p*t=k^2 ∨ p*t=l^2) : False := by
  have g := offset_lock e i j w
  apply mul_ne_zero r n
  rcases f with u|u
  · have b := congrArg D u
    rw [dprod,dsq,i,g,mul_zero,add_zero,mul_zero] at b
    exact b
  have b := congrArg D u
  rw [dprod,dsq,j,g,mul_zero,add_zero,mul_zero] at b
  exact b

theorem log_separate (i : D c=0) (j : E a=0)
    (n : a≠0) (h : c≠0) (u : Function.Commute D E) :
    E (D (a/c)/(a/c))=0 := by
  rw [show D (a/c)/(a/c)=D a/a by
    rw [D.leibniz_div_const _ _ i,smul_eq_mul]
    field_simp]
  exact ddiv E (by rw [←u a,j,map_zero]) j

variable {F : Frame K} {Q : Sky K} {x y d e f : K}

theorem advanced (h : Travel F Q) (i : Maxwell F ⟨a,0,c⟩) (n : e≠0) (ny : y≠0)
    (b : Blend Q ⟨a,0,c⟩ ⟨d,e,f⟩ x y) :
    Data F.u F.v Q.p Q.q (Q.k/2) (Q.n/2) (Q.m/2) (a/c) (y*e^2) := by
  obtain ⟨p1,k1,m1,l1,q1⟩ := b.coefficients
  simp only [mv,side,mid,zero_pow (by decide : 2≠0),mul_zero,add_zero,zero_add] at p1 k1 m1 l1 q1
  have rk := h.k.div (Fixed.two F)
  have rl := h.n.div (Fixed.two F)
  have rm := h.m.div (Fixed.two F)
  have nt := mul_ne_zero ny (pow_ne_zero 2 n)
  have P : Q.p*(y*e^2)=(Q.k/2)^2+x*a^2*(y*e^2) := by
    rw [←p1,←k1];ring
  have R : Q.q*(y*e^2)=(Q.n/2)^2+x*c^2*(y*e^2) := by
    rw [←q1,←l1];ring
  have T : offset (Q.k/2) (Q.n/2) (Q.m/2) (y*e^2)= -(x*a*c*(y*e^2)) := by
    rw [offset,←m1,←k1,←l1];ring
  have na : a≠0 := by
    intro g
    apply nonvanishing (k:=Q.k/2) (l:=Q.n/2) (m:=Q.m/2) _ rk.u rl.u rm.u nt h.moves
    · exact .inl (by rw [P,g];ring)
    rw [T,g];ring
  have nc : c≠0 := by
    intro g
    apply nonvanishing (k:=Q.k/2) (l:=Q.n/2) (m:=Q.m/2) _ rk.v rl.v rm.v nt h.other
    · exact .inr (by rw [R,g];ring)
    rw [T,g];ring
  obtain ⟨_,u,_,v⟩ := i
  simp only [map_zero] at u v
  refine ⟨h.moves,h.other,h.vp,h.uq,rk.u,rl.u,rm.u,rk.v,rl.v,rm.v,
    div_ne_zero na nc,nt,?_,?_,by rw [←F.uv,h.vp,map_zero],
    log_separate u.symm v.symm na nc F.uv⟩
  · rw [P,T];field_simp;ring
  rw [mul_right_comm Q.q (a/c),R,T];field_simp;ring

theorem one_cross (h : Travel F Q) (i : Maxwell F ⟨a,0,c⟩) (n : e≠0) (ny : y≠0)
    (b : Blend Q ⟨a,0,c⟩ ⟨d,e,f⟩ x y) : d=0 ∧ f=0 := by
  obtain ⟨k0,l0⟩ := (advanced h i n ny b).odd
  obtain ⟨_,k1,_,l1,_⟩ := b.coefficients
  simp only [side,mul_zero,zero_add] at k1 l1
  rw [←k1] at k0
  rw [←l1] at l0
  constructor
  · apply mul_left_cancel₀ (mul_ne_zero ny n)
    rw [mul_zero]
    linear_combination k0
  apply mul_left_cancel₀ (mul_ne_zero ny n)
  rw [mul_zero]
  linear_combination l0

end Ratio

end Cross.Duo
