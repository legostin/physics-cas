module

public import PhysicsCAS.CrossRatios
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1200000
@[expose] public section
noncomputable section
namespace Cross

variable {K : Type*} [Field K] [CharZero K]

/-! A transverse logarithmic derivative of a Maxwell factor is
constant in both null directions, even when the factor need not be. -/

def ray (a x y : K) : Ray K := ⟨a,x*a,y*a⟩

structure Slope (F : Frame K) (x y b : K) : Prop where
  u : F.u b = 0
  v : F.v b = 0
  rate : F.v x = (y-x^2)*b

variable {F : Frame K} {Q : Sky K} {x y z w a b : K}

omit [CharZero K] in
theorem Ray.normalize (A : Ray K) (n : A.a ≠ 0) :
    ray A.a (A.b/A.a) (A.c/A.a) = A := by
  simp [ray,div_mul_cancel₀ _ n]

theorem Maxwell.velocity (f : Maxwell F (ray a x y)) (n : a ≠ 0)
    (hx : F.r x=0) (hy : F.r y=0) :
    F.v a/a = x*(F.r a/a) ∧ F.v x = (y-x^2)*(F.r a/a) := by
  have m := f.fourth
  have k := f.third
  simp only [ray,dprod,hx,hy] at m k
  constructor
  · field_simp
    linear_combination -m
  field_simp
  linear_combination -k + x*m

theorem Maxwell.drift (f : Maxwell F (ray a x y)) (n : a ≠ 0)
    (s : y-x^2 ≠ 0) (hx : F.l x=0) :
    F.u a/a = (x*F.u x-F.u y)/(y-x^2) := by
  have j := f.first
  have k := f.second
  simp only [ray,dprod,hx] at j k
  field_simp
  linear_combination x*j - k

theorem silent_diff (D E : Op K) (g : Function.Commute D E)
    (t : K) (a : D t = 0) : D (E t)=0 := by
  rw [g t,a,map_zero]

theorem Monic.lock (g : Monic Q x y z w) (h : Travel F Q)
    (f : Maxwell F (ray a x y)) (n : a ≠ 0) :
    Slope F x y (F.r a/a) := by
  obtain ⟨l,_⟩ := g.left h
  obtain ⟨i,j⟩ := g.right h
  obtain ⟨s,t⟩ := f.velocity n i j
  have d := g.simple h
  refine ⟨?_,?_,t⟩
  · rw [log_comm F.u F.r F.ur,f.drift n d l]
    apply ddiv
    · rw [map_sub,dprod,i,silent_diff F.r F.u F.ur.symm _ i,
        silent_diff F.r F.u F.ur.symm _ j]
      ring
    rw [map_sub,j,dsq,i]
    ring
  rw [log_comm F.v F.r F.vr,s]
  have e := (eq_div_iff d).mpr (show F.r a/a*(y-x^2) = F.v x by rw [t,mul_comm])
  rw [e,dprod,i,silent_diff F.r F.v F.vr.symm _ i |> ddiv F.r
    (b := show F.r (y-x^2)=0 by rw [map_sub,j,dsq,i]; ring)]
  ring

end Cross
