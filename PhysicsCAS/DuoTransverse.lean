module

public import PhysicsCAS.DuoSlopes
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace Cross.Duo

variable {K : Type*} [Field K] [CharZero K]

/-! Two transverse Maxwell fields, with arbitrary transverse
coordinate dependence. A nonzero middle term would force enough
inherited symmetry to apply the two-null-derivative calculation. -/

variable {D E : Op K} {a c d f p q t x y : K}

theorem Gram.weight_fixed (g : Gram p q t a c d f x y) (n : p*q-t^2≠0)
    (dp : D p=0) (dq : D q=0) (dt : D t=0)
    (da : D a=0) (dc : D c=0) (dd : D d=0) (df : D f=0) : D x=0 := by
  have i := congrArg D g.first
  have j := congrArg D g.last
  have k := congrArg D g.middle
  simp only [map_add,dprod,dsq,dp,dq,dt,da,dc,dd,df] at i j k
  apply mul_left_cancel₀ (pow_ne_zero 2 (g.det n))
  rw [mul_zero]
  linear_combination f^2*i + d^2*j - 2*d*f*k

variable {F : Frame K} {A B : Ray K} {Q : Sky K} {x y S T : K}

theorem from_either (i : S≠0) (s : Wave F S) (k : F.r S⁻¹=0 ∨ F.l S⁻¹=0) :
    invWave F.u F.v S⁻¹ := by
  rcases k with r|l
  · exact weight i s r
  have z := zero_inverse _ l
  rw [inv_inv] at z
  exact reciprocal i (inv_mul_cancel₀ i) (by rw [s,F.lr S,z,map_zero])

theorem transverse_gram (h : Travel F Q) (g : Gram Q.p Q.q (Q.m/2) a c d f x y)
    (p : Q.m/2≠0) (dc : F.r c=0) (df : F.r f=0) (ea : F.l a=0) (ed : F.l d=0) :
    (F.r x=0 ∧ F.r y=0) ∨ (F.l x=0 ∧ F.l y=0) := by
  have i := (h.m.div (Fixed.two F)).r
  have j := (h.m.div (Fixed.two F)).l
  have n : Q.p*Q.q-(Q.m/2)^2≠0 := det_ne h
  rcases g.one_axis n p h.q F.lr.symm h.rp h.rq i dc df h.lp h.lq j ea ed with u|v
  · left
    exact ⟨g.weight_fixed n h.rp h.rq i u.1 dc u.2 df,
      g.swap.weight_fixed n h.rp h.rq i u.2 df u.1 dc⟩
  right
  exact ⟨g.weight_fixed n h.lp h.lq j ea v.1 ed v.2,
    g.swap.weight_fixed n h.lp h.lq j ed v.2 ea v.1⟩

theorem transverse_case (h : Travel F Q) (u : Blend Q (⟨a,0,c⟩) (⟨d,0,f⟩) S⁻¹ T⁻¹)
    (i : Maxwell F ⟨a,0,c⟩) (j : Maxwell F ⟨d,0,f⟩)
    (l : S≠0) (r : T≠0) (w : Wave F S) (z : Wave F T) : Pure Q := by
  obtain ⟨p,k,m,n,q⟩ := u.coefficients
  simp only [mv,side,mid,zero_pow (by decide : 2≠0),mul_zero,add_zero] at k m n p q
  obtain ⟨a1,a2,a3,a4⟩ := i
  obtain ⟨b1,b2,b3,b4⟩ := j
  simp only [map_zero] at a1 a2 a3 a4 b1 b2 b3 b4
  refine ⟨k.symm,?_,n.symm⟩
  by_contra e
  have g : Gram Q.p Q.q (Q.m/2) a c d f S⁻¹ T⁻¹ := ⟨p,q,by linear_combination m/2⟩
  have both := transverse_gram h g (div_ne_zero e (by norm_num)) a3 b3 a1 b1
  have wx := from_either l w (both.imp And.left And.left)
  have wy := from_either r z (both.imp And.right And.right)
  have one : Fixed F (0:K) := Fixed.zero F
  have core : mid S⁻¹ T⁻¹ a 0 c d 0 f=Q.m/2 := by
    simp only [mid,zero_pow (by decide : 2≠0),mul_zero,add_zero]
    linear_combination m/2
  have s : Settings F.u F.v a 0 c d 0 f S⁻¹ T⁻¹ := by
    refine ⟨⟨F.uv,inv_ne_zero l,inv_ne_zero r,
      a4.symm,one.v,a2.symm,b4.symm,one.v,b2.symm,one.u,one.u,
      ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,wx,wy⟩
    · rw [mv,p];exact h.moves
    · rw [mv,q];exact h.other
    · rw [mv,p,h.vp]
    · rw [mv,q,h.uq]
    · simp [side]
    · simp [side]
    · simp [side]
    · simp [side]
    · rw [core];exact (h.m.div (Fixed.two F)).u
    rw [core];exact (h.m.div (Fixed.two F)).v
  exact div_ne_zero e (show (2:K)≠0 by norm_num) (core.symm.trans s.cancel)

theorem transverse (h : Travel F Q) (u : Blend Q A B S⁻¹ T⁻¹)
    (i : Maxwell F A) (j : Maxwell F B)
    (l : S≠0) (r : T≠0) (w : Wave F S) (z : Wave F T)
    (v : A.b=0) (k : B.b=0) : Pure Q := by
  obtain ⟨a,b,c⟩ := A
  obtain ⟨d,e,f⟩ := B
  change b=0 at v
  change e=0 at k
  subst b e
  exact transverse_case h u i j l r w z

end Cross.Duo
