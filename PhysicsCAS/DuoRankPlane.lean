module

public import PhysicsCAS.DuoRankGram
public import PhysicsCAS.DuoOne
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace Cross.Duo

variable {K : Type*} [Field K] [CharZero K]

/-! A longitudinal contribution can survive boundedness only
when the total middle coefficient vanishes. This is weaker than
what the two scalar wave equations imply about the individual factors. -/

variable {D E : Op K} {a b c d e f x y : K}

theorem Shape.rank_long (g : Shape D E a 0 c 0 e 0 x y) (h : e≠0)
    (z : Bounded D E y⁻¹) : mid x y a 0 c 0 e 0=0 := by
  by_contra n
  have na : a≠0 := fun j => g.up (by simp [mv,j])
  have nc : c≠0 := fun j => g.down (by simp [mv,j])
  have ex := (mul_eq_zero.mp (g.exchange.hold (g.exchange.free h)).2).resolve_right na
  have dx := (mul_eq_zero.mp (g.exchange.flip.hold (g.exchange.flip.free h)).2).resolve_right nc
  have da : D a≠0 := fun j => g.up (by simp [mv,dx,j])
  have ec : E c≠0 := fun j => g.down (by simp [mv,ex,j])
  have mx : D (x*a)≠0 := by rw [dprod,dx,zero_mul,zero_add];exact mul_ne_zero g.nx da
  have q : E (x*a)=0 := by rw [dprod,ex,g.da,zero_mul,mul_zero,add_zero]
  apply no_inverse mx q g.dc ec g.m g.r n g.swap
  have w : x*a*c-mid x y a 0 c 0 e 0=y*(-(2*e^2)) := by unfold mid;ring
  have j : E (-(2*e^2))=0 := by rw [map_neg,dprod,dn,dsq,g.de];ring
  rw [w,mul_inv]
  exact z.mul (left g.swap (zero_inverse _ j))

variable {F : Frame K} {A B : Ray K} {Q : Sky K} {x y S T : K}

theorem finite_gram (h : Travel F Q) (u : Blend Q ⟨a,0,c⟩ ⟨d,0,f⟩ S⁻¹ T⁻¹)
    (i : Maxwell F ⟨a,0,c⟩) (j : Maxwell F ⟨d,0,f⟩) (l : S≠0) (r : T≠0)
    (s : Bounded F.u F.v S) (w : Bounded F.u F.v T) : Pure Q := by
  obtain ⟨p,k,m,n,q⟩ := u.coefficients
  simp only [mv,side,mid,zero_pow (by decide : 2≠0),mul_zero,add_zero] at k m n p q
  obtain ⟨_,a2,_,a4⟩ := i
  obtain ⟨_,b2,_,b4⟩ := j
  simp only [map_zero] at a2 a4 b2 b4
  refine ⟨k.symm,?_,n.symm⟩
  by_contra b
  have g : Gram Q.p Q.q (Q.m/2) a c d f S⁻¹ T⁻¹ := ⟨p,q,by linear_combination m/2⟩
  have o := h.m.div (Fixed.two F)
  have z := pow_ne_zero 2 (div_ne_zero b (show (2:K)≠0 by norm_num))
  apply no_inverse h.moves h.vp h.uq h.other (by rw [dsq,o.u,mul_zero])
    (by rw [dsq,o.v,mul_zero]) z F.uv
  exact g.bound (inv_ne_zero l) (inv_ne_zero r) (det_ne h) h.moves h.vp h.uq h.other
    o.v a4.symm b4.symm a2.symm b2.symm F.uv (by rwa [inv_inv]) (by rwa [inv_inv])

theorem finite_one (h : Travel F Q) (u : Blend Q ⟨a,0,c⟩ ⟨d,e,f⟩ S⁻¹ T⁻¹)
    (i : Maxwell F ⟨a,0,c⟩) (j : Maxwell F ⟨d,e,f⟩) (l : S≠0) (r : T≠0)
    (s : Bounded F.u F.v S) (w : Bounded F.u F.v T) : Pure Q := by
  by_cases b : e=0
  · subst e
    exact finite_gram h u i j l r s w
  obtain ⟨v,k⟩ := Ratio.one_cross h i b (inv_ne_zero r) u
  subst d f
  obtain ⟨v,k⟩ := one_long h i j u
  obtain ⟨o,p⟩ := u.odd h v k l r
  have m := u.coefficients.2.2.1
  have z := (u.shape h v k l r).rank_long b (by rwa [inv_inv])
  exact ⟨o,m.symm.trans (by rw [z,mul_zero]),p⟩

end Cross.Duo
