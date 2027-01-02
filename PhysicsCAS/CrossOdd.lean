module

public import PhysicsCAS.CrossSlope
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1200000
@[expose] public section
noncomputable section
namespace Cross

variable {K : Type*} [Field K] [CharZero K]

/-! Eliminate the two odd coefficients of the target quartic. -/

variable {D : Op K} {F : Frame K} {Q : Sky K} {x y z w b d : K}

theorem cubic_leaf {T H J : K} (nt : D T ≠ 0) (nb : b ≠ 0)
    (hb : D b=0) (hd : D d=0) (hH : D H=0) (hJ : D J=0)
    (e : (b+d)*(T^3+H*T)+2*(b-d)*J=0) : J=0 := by
  have j := congrArg D e
  simp only [map_add,map_sub,map_zero,dprod,dn,dcube,hb,hd,hH,hJ] at j
  have k : (b+d)*(3*T^2+H) = 0 := by
    apply mul_right_cancel₀ nt
    rw [zero_mul]
    linear_combination j
  have c : b+d = 0 := by
    refine (mul_eq_zero.mp k).resolve_right (fun f => ?_)
    have g := congrArg D f
    simp only [map_add,dprod,dn,dsq,hH,map_zero] at g
    exact (mul_ne_zero (mul_ne_zero (show (6:K)≠0 by norm_num) (nonzero nt)) nt)
      (by linear_combination g)
  apply mul_left_cancel₀ (mul_ne_zero (show (4:K) ≠ 0 by norm_num) nb)
  rw [mul_zero]
  linear_combination e - (T^3+H*T-2*J)*c

omit [CharZero K] in
theorem Monic.odd_identity (g : Monic Q x y z w) :
    (Q.k/Q.p)*(Q.m/Q.p-(Q.k/Q.p)^2)-2*(Q.n/Q.p) =
    (x-z)*((y-x^2)-(w-z^2)) := by
  rw [←g.k,←g.m,←g.n]
  ring

omit [CharZero K] in
theorem Monic.symmetric_identity (g : Monic Q x y z w) :
    2*(Q.m/Q.p)-3*(Q.k/Q.p)^2 = 2*((y-x^2)+(w-z^2))-(x-z)^2 := by
  rw [←g.k,←g.m]
  ring

theorem Monic.odd (g : Monic Q x y z w) (h : Travel F Q)
    (a : Slope F x y b) (c : Slope F z w d) :
    (Q.k/Q.p)*(Q.m/Q.p-(Q.k/Q.p)^2)-2*(Q.n/Q.p) = 0 := by
  obtain ⟨r,_,p,q⟩ := g.rates h.still
  by_cases e : F.v x = 0
  · have v : F.v y ≠ 0 := by
      intro j
      apply h.varies
      rw [q,j,e]
      ring
    have t : x-z=0 := (mul_eq_zero.mp (show (x-z)*F.v y=0 by rw [←p,e,mul_zero])).resolve_right v
    rw [g.odd_identity,t,zero_mul]
  have nb : b ≠ 0 := by
    intro j
    exact e (by rw [a.rate,j,mul_zero])
  have nt : F.v (x-z) ≠ 0 := by
    rw [map_sub,r,sub_neg_eq_add,←two_mul]
    exact mul_ne_zero (by norm_num) e
  have k := ddiv F.v h.k.v h.vp
  have m := ddiv F.v h.m.v h.vp
  have n := ddiv F.v h.n.v h.vp
  have s : (y-x^2)*b+(w-z^2)*d=0 := by rw [←a.rate,←c.rate,r,add_neg_cancel]
  apply cubic_leaf (H:=2*(Q.m/Q.p)-3*(Q.k/Q.p)^2) nt nb a.v c.v
  · rw [map_sub,dprod,dprod,dsq,k,m,dn,dn]
    ring
  · rw [map_sub,dprod,dprod,map_sub,dsq,k,m,n,dn]
    ring
  rw [g.odd_identity,g.symmetric_identity]
  linear_combination 4*(x-z)*s

theorem quadratic_leaf {k m n p : K} (nz : D p ≠ 0)
    (hk : D k=0) (hm : D m=0) (hn : D n=0)
    (e : k*m*p-k^3-2*n*p^2=0) : k=0 ∧ n=0 := by
  have a := congrArg D e
  simp only [map_sub,dprod,dsq,dcube,dn,hk,hm,hn,map_zero] at a
  have b : k*m-4*n*p=0 := by
    apply mul_right_cancel₀ nz
    rw [zero_mul]
    linear_combination a
  have f := congrArg D b
  simp only [map_sub,dprod,dn,hk,hm,hn,map_zero] at f
  have g : n=0 := by
    apply mul_right_cancel₀ nz
    rw [zero_mul]
    linear_combination -f/4
  refine ⟨?_,g⟩
  by_contra ne
  exact (pow_ne_zero 3 ne) (by linear_combination p*b - e + 2*p^2*g)

theorem Monic.even (g : Monic Q x y z w) (h : Travel F Q)
    (a : Slope F x y b) (c : Slope F z w d) : Q.k = 0 ∧ Q.n = 0 := by
  have j := g.odd h a c
  have p := h.p
  field_simp at j
  apply quadratic_leaf h.moves h.k.u h.m.u h.n.u
  linear_combination j

end Cross
