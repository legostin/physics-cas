module

public import PhysicsCAS.Axial
public import PhysicsCAS.SeparateHorner
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1800000
@[expose] public section
noncomputable section
namespace Cross.Axial

variable {K : Type*} [Field K] [CharZero K]

/-! The exceptional normalized wave equations imply three
quadratic relations and one compatibility condition. Complete the
squares to reduce them to a two-by-two orthogonality problem. -/

structure Equations (w k a b c d : K) : Prop where
  first : (1-k)*(w*a^2-c^2)=w*a
  mixed : 2*(1-k)*(a*b-c*d)=b-k^2*c
  last : 4*(1-k)*(b^2-w*d^2)+4*k^2*w*d+w*k^2*(1+k)=0
  compatible : (4*a-4*d-k)*w*(d+k*a)=4*(c-b)*(b+k*c)

variable {w k a b c d : K}

omit [CharZero K] in
theorem reflect (n : w≠0) (u : w*a^2-c^2=w) (v : a*b=c*d)
    (t : b^2-w*d^2= -w*k^2) :
    (b=k*c ∧ d=k*a) ∨ (b= -k*c ∧ d= -k*a) := by
  let m := w*a*d-b*c
  have e : m^2=(w*k)^2 := by
    unfold m
    linear_combination -t*w+w*(a*b-c*d)*v-(b^2-w*d^2)*u
  have f : w*b=m*c := by
    unfold m
    linear_combination w*a*v-b*u
  have g : w*d=m*a := by
    unfold m
    linear_combination c*v-d*u
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with i|i
  · left
    rw [i] at f g
    exact ⟨mul_left_cancel₀ n (by linear_combination f),mul_left_cancel₀ n
      (by linear_combination g)⟩
  right
  rw [i] at f g
  exact ⟨mul_left_cancel₀ n (by linear_combination f),mul_left_cancel₀ n
    (by linear_combination g)⟩

theorem Equations.branches (e : Equations w k a b c d) (n : w≠0) (l : 1-k≠0) :
    (b=k*c ∧ 2*d=k*(2*a-1)) ∨
    (b= -k*c ∧ 2*(1-k)*d=k*(1+k)-2*(1-k)*k*a) := by
  let x := 2*(1-k)
  have nx : x≠0 := mul_ne_zero (by norm_num) l
  have i : w*(x*a-1)^2-(x*c)^2=w := by
    unfold x
    linear_combination 4*(1-k)*e.first
  have j : (x*a-1)*(x*b)=(x*c)*(x*d-k^2) := by
    unfold x
    linear_combination 2*(1-k)*e.mixed
  have h : (x*b)^2-w*(x*d-k^2)^2= -w*k^2 := by
    unfold x
    linear_combination (1-k)*e.last
  rcases reflect n i j h with ⟨p,q⟩|⟨p,q⟩
  · left
    refine ⟨mul_left_cancel₀ nx (by linear_combination p),?_⟩
    apply mul_left_cancel₀ l
    unfold x at q
    linear_combination q
  right
  refine ⟨mul_left_cancel₀ nx (by linear_combination p),?_⟩
  unfold x at q
  linear_combination q

end Cross.Axial
