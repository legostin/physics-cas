module

public import PhysicsCAS.AxialBranches
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 3600000
@[expose] public section
noncomputable section
namespace Cross.Axial

variable {K : Type*} [Field K] [CharZero K]

/-! A conserved transverse trace is incompatible with both
possible values, even at the stationary value k = -2. -/

open Separate

structure Flow (D L : Op K) (w k : K) : Prop where
  nw : w≠0
  nk : k≠0
  dw : D w=w
  dk : D k=k*(k+2)/2
  lk : L k=0

variable {D L : Op K} {w k a b c d x y : K}

theorem Flow.check (g : Flow D L w k) (t : List K) (f : frozen D t)
    (n : val (-2) t≠0) : val k t≠0 := by
  by_cases z : D k=0
  · have i := g.dk
    rw [z] at i
    have p := (mul_eq_zero.mp ((div_eq_zero_iff.mp i.symm).resolve_right (by norm_num))).resolve_left g.nk
    rw [eq_neg_of_add_eq_zero_left p]
    exact n
  exact fun q => n (val_zero _ ((val_iff z f).mp q))

theorem Flow.safe (g : Flow D L w k) : k+1≠0 ∧ 1-k≠0 ∧ 2*k+3≠0 := by
  refine ⟨?_,?_,?_⟩
  · have x := g.check [1,1] (by simp [frozen]) (by norm_num [val])
    convert x using 1
    simp [val,add_comm]
  · have x := g.check [1,-1] (by simp [frozen]) (by norm_num [val])
    convert x using 1
    simp [val,sub_eq_add_neg]
  have x := g.check [3,2] (by simp [frozen,dn]) (by norm_num [val])
  convert x using 1
  simp [val,add_comm,mul_comm]

theorem Flow.plus_false (g : Flow D L w k) (u : D x=0) (h : plusD k*x=w*plusN k) : False := by
  let t : List K := [0,-216,-927,-1437,-907,-21,292,170,42,4]
  have n := g.check t (by simp [t,frozen,dn]) (by norm_num [val,t])
  have f := congrArg D h
  unfold plusD plusN at f h
  simp only [map_add,map_sub,dprod,dsq,dn,D.map_one_eq_zero,u,g.dw,g.dk] at f
  apply mul_ne_zero (mul_ne_zero g.nw (show (16:K)≠0 by norm_num)) n
  simp only [t,val]
  linear_combination (16*((2*k+3)^2+4*(k-1)*(2*k+3))*k*(k+2)/2)*h-
    16*(k-1)*(2*k+3)^2*f

theorem Flow.minus_false (g : Flow D L w k) (u : D x=0) (h : minusD k*x=w*minusN k) : False := by
  let t : List K := [0,-24,-51,-27,12,18,7,1]
  have n := g.check t (by simp [t,frozen,dn]) (by norm_num [val,t])
  have f := congrArg D h
  unfold minusD minusN at f h
  simp only [map_add,map_sub,dprod,dsq,dn,D.map_one_eq_zero,u,g.dw,g.dk] at f
  apply mul_ne_zero (mul_ne_zero g.nw (show (16:K)≠0 by norm_num)) n
  simp only [t,val]
  linear_combination (16*(k+1)*k*(k+2))*h-16*(k+1)^2*f

theorem incompatible (g : Flow D L w k) (e : Equations w k a b c d)
    (t : D (b+c)=L (a+d)) : False := by
  obtain ⟨p,n,j⟩ := g.safe
  have r : k-1≠0 := by intro h;apply n;linear_combination -h
  rcases e.split g.nw g.nk p n with ⟨i,l,v⟩|⟨i,l,v⟩
  · have o := congrArg L i
    have f := congrArg L l
    simp only [map_add,map_sub,dprod,dn,L.map_one_eq_zero,g.lk] at o f
    have ma : L a=0 := by
      apply mul_left_cancel₀ j
      linear_combination o/4
    have md : L d=0 := by
      rw [ma] at f
      linear_combination f/2
    apply g.plus_false _ v
    rw [dsq,t,map_add,ma,md,add_zero,mul_zero]
  have o := congrArg L i
  have f := congrArg L l
  simp only [map_add,map_sub,map_neg,dprod,dn,L.map_one_eq_zero,g.lk,map_zero] at o f
  have ma : L a=0 := by
    apply mul_left_cancel₀ (mul_ne_zero r p)
    linear_combination o/4
  have md : L d=0 := by
    rw [ma] at f
    linear_combination -f/4
  apply g.minus_false _ v
  rw [dsq,t,map_add,ma,md,add_zero,mul_zero]

end Cross.Axial
