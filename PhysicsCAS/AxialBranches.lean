module

public import PhysicsCAS.AxialBoost
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1800000
@[expose] public section
noncomputable section
namespace Cross.Axial

variable {K : Type*} [Field K] [CharZero K]

/-! In the two orientation branches, the trace of transverse
transport has one of two prescribed squared values. -/

variable {w k a b c d : K}

def plusN (k : K) := k*(k+1)^2*(k+3)*(k+4)
def plusD (k : K) := 16*(k-1)*(2*k+3)^2
def minusN (k : K) := k*(k+3)*(k^2-k-4)
def minusD (k : K) := 16*(k+1)^2

def Plus (w k a b c d : K) :=
  4*(2*k+3)*a=k ∧ 2*d=k*(2*a-1) ∧ plusD k*(b+c)^2=w*plusN k

def Minus (w k a b c d : K) :=
  4*(k-1)*(k+1)*a= -(k*(k+3)) ∧ 4*a-4*d-k=0 ∧ minusD k*(b+c)^2=w*minusN k

theorem Equations.plus (e : Equations w k a b c d)
    (n : w≠0) (j : k≠0) (x : b=k*c) (y : 2*d=k*(2*a-1)) : Plus w k a b c d := by
  subst b
  have t := e.compatible
  rw [show d=k*a-k/2 by linear_combination y/2] at t
  have p : 4*(2*k+3)*a=k := by
    apply mul_left_cancel₀ (mul_ne_zero n j)
    linear_combination 2*t-16*k*e.first
  refine ⟨p,y,?_⟩
  unfold plusD plusN
  linear_combination 16*(2*k+3)^2*(1+k)^2*e.first +
    ((k-1)*(4*(2*k+3)*a+k)+4*(2*k+3))*w*(1+k)^2*p

omit [CharZero K] in
theorem Equations.minus (e : Equations w k a b c d)
    (n : w≠0) (j : k≠0) (f : k+1≠0) (x : b= -k*c)
    (y : 2*(1-k)*d=k*(1+k)-2*(1-k)*k*a) : Minus w k a b c d := by
  subst b
  have t := e.compatible
  have m : d+k*a≠0 := by
    intro i
    apply mul_ne_zero j f
    linear_combination 2*(1-k)*i-y
  have g : 4*a-4*d-k=0 := by
    apply mul_right_cancel₀ (mul_ne_zero n m)
    linear_combination t
  have p : 4*(k-1)*(k+1)*a= -(k*(k+3)) := by
    linear_combination -2*y-(1-k)*g
  refine ⟨p,g,?_⟩
  unfold minusD minusN
  linear_combination 16*(k+1)^2*(k-1)*e.first +
    w*(4*(k-1)*(k+1)*a-k*(k+3)+4*(k+1))*p

theorem Equations.split (e : Equations w k a b c d)
    (n : w≠0) (j : k≠0) (f : k+1≠0) (l : 1-k≠0) :
    Plus w k a b c d ∨ Minus w k a b c d := by
  rcases e.branches n l with ⟨x,y⟩|⟨x,y⟩
  · exact .inl (e.plus n j x y)
  exact .inr (e.minus n j f x y)

end Cross.Axial
