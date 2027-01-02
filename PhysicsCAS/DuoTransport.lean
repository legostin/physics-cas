module

public import PhysicsCAS.DuoBackground
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace Cross.Duo

variable {K : Type*} [Field K] [CharZero K]

/-! Independent scalar waves still impose a common
transport constraint on the variable coefficients. -/

variable {D E : Op K} {a b c d e f x y : K}

theorem flux_step (i : invWave D E x) (t : E a=0) (k : Function.Commute D E)
    (j : D (x*a)=0) (l : E x*a≠0) (n : x≠0) : D x=0 ∧ D a=0 := by
  have r := congrArg E j
  rw [dprod] at j
  rw [dprod,map_add,dprod,dprod,←k x,←k a,t,map_zero,map_zero] at r
  unfold invWave at i
  have u : D x=0 := by
    apply mul_right_cancel₀ l
    rw [zero_mul]
    linear_combination x*r - E x*j - a*i
  rw [u,zero_mul,zero_add] at j
  exact ⟨u,(mul_eq_zero.mp j).resolve_left n⟩

theorem Settings.transport (s : Settings D E a 0 c d 0 f x y) :
    E x*a*y*D (x*a)+E y*d*x*D (y*d)=0 := by
  have h := congrArg D s.block
  simp only [map_add,map_zero,dprod,dsq] at h
  have u := s.wx
  have v := s.wy
  unfold invWave at u v
  rw [dprod D x a,dprod D y d]
  linear_combination (x*y*h-y*a^2*u-x*d^2*v)/2

theorem Settings.silent (s : Settings D E a 0 c d 0 f x y) :
    c*D (x*a)+f*D (y*d)=0 := by
  have m := s.m
  simp only [mid,zero_pow (by decide : 2≠0),mul_zero,add_zero,map_add,dprod,s.dc,s.df] at m
  rw [dprod,dprod]
  linear_combination m

theorem Settings.orthogonal (s : Settings D E a 0 c d 0 f x y)
    (t : mid x y a 0 c d 0 f ≠ 0) : E x*a=0 := by
  by_contra z
  have l : E y*d≠0 := by
    intro r
    apply mul_ne_zero z (mul_ne_zero_iff.mp z).2
    linear_combination s.block - d*r
  have g : E x*a*y*f-E y*d*x*c ≠ 0 := by
    intro n
    apply mul_ne_zero z t
    unfold mid
    linear_combination d*n + x*c*s.block
  have u : D (x*a)=0 := by
    apply mul_left_cancel₀ g
    rw [mul_zero]
    linear_combination f*s.transport-E y*d*x*s.silent
  have v : D (y*d)=0 := by
    apply mul_left_cancel₀ g
    rw [mul_zero]
    linear_combination E x*a*y*s.silent - c*s.transport
  obtain ⟨dx,da⟩ := flux_step s.wx s.da s.swap u z s.nx
  obtain ⟨dy,dd⟩ := flux_step s.wy s.dd s.swap v l s.ny
  exact (s.moves dx dy).elim (fun q => q da) (fun q => q dd)

theorem Settings.present (s : Settings D E a 0 c d 0 f x y)
    (t : mid x y a 0 c d 0 f≠0) : a≠0 := by
  intro h
  subst a
  have u : mid y x f 0 d c 0 0 ≠ 0 := by
    unfold mid at *
    convert t using 1
    ring
  have i := s.exchange.flip.orthogonal u
  have j : f≠0 := fun k => t (by simp [mid,k])
  have dy := (mul_eq_zero.mp i).resolve_right j
  have m := s.silent
  simp only [mul_zero,map_zero,zero_add] at m
  have r := (mul_eq_zero.mp m).resolve_left j
  rw [dprod,dy,zero_mul,zero_add] at r
  have dd := (mul_eq_zero.mp r).resolve_left s.ny
  exact s.up (by simp [mv,dy,dd])

end Cross.Duo
