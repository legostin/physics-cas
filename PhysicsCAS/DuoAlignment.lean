module

public import PhysicsCAS.DuoBase
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace Cross.Duo

variable {K : Type*} [Field K] [CharZero K]

/-! A longitudinal component prevents either pair of columns
from being proportional. Otherwise the varied extreme value would
satisfy a fixed quadratic with nonzero constant term. -/

variable {D E : Op K} {a b c d e f x y : K}

theorem obstruction {p k m n t : K} (d : D p≠0)
    (u : D k=0) (v : D m=0) (w : D n=0)
    (l : p=t*k) (h : m*t=t^2*n+2*k) : False := by
  rw [l,dprod,u,mul_zero,add_zero] at d
  obtain ⟨i,j⟩ := mul_ne_zero_iff.mp d
  have f := congrArg D h
  simp only [map_add,dprod,dn,dsq,u,v,w] at f
  have a : m=2*t*n := by
    apply mul_right_cancel₀ i
    linear_combination f
  have g := congrArg D a
  simp only [dprod,v,dn,w] at g
  have b : n=0 := by
    apply mul_left_cancel₀ i
    rw [mul_zero]
    linear_combination -g / 2
  apply j
  rw [b] at h a
  linear_combination (t*a-h)/2

theorem Shape.free (s : Shape D E a b c d e f x y) (l : b≠0) :
    a*e-b*d≠0 := by
  intro z
  have i : a=(a/b)*b := (div_mul_cancel₀ a l).symm
  have j : d=(a/b)*e := by
    field_simp
    linear_combination -z
  apply obstruction (t:=a/b) s.up s.k s.m s.o
  · unfold mv side
    linear_combination x*a*i + y*d*j
  unfold mid side
  linear_combination (x*c*(a/b)-2*x*b)*i + (y*f*(a/b)-2*y*e)*j

theorem Shape.hold (s : Shape D E a b c d e f x y) (l : a*e-b*d≠0) :
    E x*a=0 ∧ E y*d=0 := by
  constructor
  · apply mul_left_cancel₀ l
    rw [mul_zero]
    linear_combination e*s.block - d*s.stop
  apply mul_left_cancel₀ l
  rw [mul_zero]
  linear_combination a*s.stop - b*s.block

theorem Shape.must (s : Shape D E a b c d e f x y) (l : b≠0) :
    D x≠0 ∨ D y≠0 := by
  by_contra! z
  have i := s.flip.free l
  have h := s.m
  have k := s.k
  simp only [side,mid,map_add,dprod,dn,dsq,z.1,z.2,s.dc,s.df,s.fb,s.fe] at h k
  have p : D a=0 := by
    apply mul_left_cancel₀ (mul_ne_zero s.nx i)
    rw [mul_zero]
    linear_combination e*h - f*k
  have q : D d=0 := by
    apply mul_left_cancel₀ (mul_ne_zero s.ny i)
    rw [mul_zero]
    linear_combination c*k - b*h
  exact (s.moves z.1 z.2).elim (fun u => u p) (fun u => u q)

theorem Shape.end_zero (s : Shape D E a b c d e f x y) (l : b≠0) :
    a=0 ∨ d=0 := by
  obtain ⟨i,j⟩ := s.hold (s.free l)
  rcases s.flip.must l with q|q
  · exact .inl ((mul_eq_zero.mp i).resolve_left q)
  exact .inr ((mul_eq_zero.mp j).resolve_left q)

end Cross.Duo
