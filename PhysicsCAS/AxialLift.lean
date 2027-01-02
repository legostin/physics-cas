module

public import PhysicsCAS.AxialMedium
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1800000
@[expose] public section
noncomputable section
namespace Cross.Axial

variable {K : Type*} [Field K] [CharZero K]

/-! Recover the two denominators as norms for the same metric.
Combining the Maxwell and wave equations eliminates both nonzero
longitudinal coefficients even on the exceptional profiles. -/

open Duo

variable {F : Frame K} {D E : Op K} {p q a b c d e f x y U V : K}

variable {S T t : K} {Q : Sky K} {A B : Ray K}

omit [CharZero K] in
theorem norm_identity (i : x*U^2+y*V^2=1) (j : x*U*b+y*V*e=0)
    (rel : b*e= -t*(U*V)) (nb : b≠0) (ne : e≠0) (nx : x≠0) :
    inner t⁻¹ U b U b=x⁻¹ := by
  have n : -t*(U*V)≠0 := by rw [←rel];exact mul_ne_zero nb ne
  have nt := neg_ne_zero.mp (mul_ne_zero_iff.mp n).1
  have nu := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp n).2).1
  have h : (x*U^2-1)*t+x*b^2=0 := by
    apply mul_left_cancel₀ nu
    linear_combination b*j-y*V*rel+U*t*i
  unfold inner
  field_simp
  linear_combination h

theorem roots_impossible (h : Travel F Q) (z : Even Q) (p0 : p^2=Q.p)
    (g : Blend Q A B S⁻¹ T⁻¹) (i : Maxwell F A) (j : Maxwell F B)
    (l : S≠0) (r : T≠0) (s : Wave F S) (w : Wave F T)
    (nb : A.b≠0) (ne : B.b≠0) : False := by
  obtain ⟨a,b,c⟩ := A
  obtain ⟨d,e,f⟩ := B
  change b≠0 at nb
  change e≠0 at ne
  obtain ⟨q,U,V,q0,ha,hc,hd,hf,k,m⟩ := align g (inv_ne_zero r) ne z h.p p0
  subst a c d f
  let t := (Q.m/2-p*q)/2
  have rel : b*e= -t*(U*V) := by
    have x := ortho g k m
    unfold t
    linear_combination x
  have det : U*e-b*V≠0 := by
    intro o
    apply nb
    linear_combination U*m-b*k-T⁻¹*V*o
  have x := norm_identity k m rel nb ne (inv_ne_zero l)
  have y := norm_identity ((add_comm _ _).trans k) ((add_comm _ _).trans m)
    (show e*b= -t*(V*U) by rw [mul_comm e,mul_comm V,rel]) ne nb (inv_ne_zero r)
  rw [inv_inv] at x y
  have M := Rays.mk_of h p0 q0
  obtain ⟨_,_,G⟩ := M.phases
  have fixed : Fixed M.frame (Q.m/2) := by
    have o := h.m.div (Fixed.two F)
    constructor <;> simp only [Rays.frame,scaled,apply_scale,o.u,o.v,o.l,o.r,mul_zero]
  exact G.no_columns fixed rfl (M.mode i) (M.mode j) nb ne rel det
    (by rw [x];exact M.reduce s) (by rw [y];exact M.reduce w)

theorem impossible (h : Travel F Q) (z : Even Q)
    (g : Blend Q A B S⁻¹ T⁻¹) (i : Maxwell F A) (j : Maxwell F B)
    (l : S≠0) (r : T≠0) (s : Wave F S) (w : Wave F T)
    (nb : A.b≠0) (ne : B.b≠0) : False := by
  by_cases a : IsSquare Q.p
  · obtain ⟨p,t⟩ := a
    exact roots_impossible h z (p:=p) (by rw [sq,t]) g i j l r s w nb ne
  let inst : Fact (¬ IsSquare Q.p) := ⟨a⟩
  have m := Quad.extend Q.p F
  let f := Quad.inc Q.p
  have u : Even (Q.over f) := by simp only [Duo.Even,Sky.over,z.1,z.2,map_zero,and_self]
  obtain ⟨p,k⟩ := Quad.root Q.p
  have t := Extend.blend f g
  rw [map_inv₀,map_inv₀] at t
  exact roots_impossible (m.travel h) u k t (m.maxwell i) (m.maxwell j)
    ((map_ne_zero f).mpr l) ((map_ne_zero f).mpr r) (m.wave s) (m.wave w)
    ((map_ne_zero f).mpr nb) ((map_ne_zero f).mpr ne)

end Cross.Axial
