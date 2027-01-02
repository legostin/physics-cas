module

public import PhysicsCAS.CrossOdd
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1200000
@[expose] public section
noncomputable section
namespace Cross

variable {K : Type*} [Field K] [CharZero K]

/-! A factor with a longitudinal component would force a quartic
identity, and then a contradiction along the opposite null direction. -/

variable {F : Frame K} {Q : Sky K} {x y z w b d : K}

theorem tilt_absurd (nx : x ≠ 0) (v : F.v x ≠ 0) (j : F.v y=4*x*F.v x)
    (t : y^2-7*y*x^2+8*x^4=0) : False := by
  have c := congrArg F.v t
  rw [show x^4=(x^2)^2 by ring] at c
  simp only [map_sub,map_add,dprod,dn,dsq,map_zero,j] at c
  have k : 3*y = 2*x^2 := by
    apply mul_right_cancel₀ (mul_ne_zero nx v)
    linear_combination -c/2
  have e := congrArg F.v k
  simp only [dprod,dn,dsq,j] at e
  exact mul_ne_zero nx v (by linear_combination e/8)

theorem tilt {m q p : K} (s : Slope F x y b)
    (np : F.u p ≠ 0) (nq : F.v q ≠ 0) (vp : F.v p=0) (uq : F.u q=0)
    (um : F.u m=0) (vm : F.v m=0)
    (a : p*y^2=q) (c : p*(2*y-4*x^2)=m) (nx : x ≠ 0) : False := by
  have ny : y≠0 := by
    intro e
    exact nonzero nq (by rw [←a,e]; ring)
  have k := congrArg F.u a
  have l := congrArg F.u c
  have j := congrArg F.v c
  have r := congrArg F.v a
  simp only [dprod,map_sub,dn,dsq,uq,um,vm,vp] at k l j r
  have iy : 2*p*F.u y = -F.u p*y := by
    apply mul_right_cancel₀ ny
    linear_combination k
  have ix : 8*p*x*F.u x = F.u p*(y-4*x^2) := by
    linear_combination iy - l
  have vy : F.v y = 4*x*F.v x := by
    apply mul_left_cancel₀ (nonzero np)
    linear_combination j/2
  have rate : 8*p*y*x*F.v x=F.v q := by
    linear_combination r - 2*p*y*vy
  have vx : F.v x ≠ 0 := by
    intro e
    exact nq (by rw [←rate,e,mul_zero])
  have nb : b ≠ 0 := by
    intro e
    exact vx (by rw [s.rate,e,mul_zero])
  rw [s.rate] at rate
  have o := congrArg F.u rate
  rw [F.uv q,uq,map_zero] at o
  simp only [dprod,map_sub,dn,dsq,s.u] at o
  apply tilt_absurd nx vx vy
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero np ny) nb)
  rw [mul_zero]
  linear_combination x*o - 4*x^2*(2*y-x^2)*b*iy - y*(y-3*x^2)*b*ix

theorem Monic.transverse (g : Monic Q x y z w) (h : Travel F Q)
    (a : Slope F x y b) (c : Slope F z w d) :
    Q.k=0 ∧ Q.n=0 ∧ x=0 ∧ z=0 := by
  obtain ⟨k,n⟩ := g.even h a c
  have j := g.k
  rw [k,zero_div] at j
  have f : z = -x := by linear_combination j
  have i := g.n
  rw [n,zero_div,f] at i
  have xx : x = 0 := by
    by_contra q
    have e : w=y := by
      apply mul_left_cancel₀ q
      linear_combination i
    have t := g.q
    have m := g.m
    rw [e] at t
    rw [e,f] at m
    refine tilt a h.moves h.other h.vp h.uq h.m.u h.m.v ?_ ?_ q
    · linear_combination (eq_div_iff h.p).mp t
    linear_combination (eq_div_iff h.p).mp m
  exact ⟨k,n,xx,by rw [f,xx,neg_zero]⟩

end Cross
