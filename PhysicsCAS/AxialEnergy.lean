module

public import PhysicsCAS.AxialSignal
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1800000
@[expose] public section
noncomputable section
namespace Cross.Axial

variable {K : Type*} [Field K] [CharZero K]

/-! Two independent columns span the amplitude plane. The
three wave equations, one of which is the orthogonality identity,
therefore annihilate all coefficients of the energy form. -/

structure Rates (D : Op K) (a b c d u z : K) : Prop where
  first : D u=a*u+b*z
  last : D z=c*u+d*z

def form (p q t u z v y : K) := p*u*v+q*(u*y+z*v)+t*z*y

def p0 (w k a c : K) := 4*(1-k)*(w*a^2-c^2)-4*w*a
def p1 (w k a b c d : K) := 4*(1-k)*(w*a*b-c*d)-2*w*b+2*k^2*c
def p2 (w k b d : K) := 4*(1-k)*(w*b^2-d^2)+4*k^2*d+k^2*(k+1)

variable {D L : Op K} {w k r a b c d u z v y : K}

variable {p q t : K}

omit [CharZero K] in
theorem erase (det : u*y-z*v≠0)
    (i : form p q t u z u z=0) (j : form p q t u z v y=0) (l : form p q t v y v y=0) :
    p=0 ∧ q=0 ∧ t=0 := by
  unfold form at *
  have n := pow_ne_zero 2 det
  refine ⟨?_,?_,?_⟩
  · apply mul_left_cancel₀ n
    linear_combination y^2*i-2*y*z*j+z^2*l
  · apply mul_left_cancel₀ n
    linear_combination -v*y*i+(u*y+z*v)*j-u*z*l
  apply mul_left_cancel₀ n
  linear_combination v^2*i-2*v*u*j+u^2*l

theorem rate_choose (D : Op K) (e : u*y-z*v≠0) :
    ∃ a b c d, Rates D a b c d u z ∧ Rates D a b c d v y := by
  refine ⟨(D u*y-D v*z)/(u*y-z*v),(u*D v-v*D u)/(u*y-z*v),
    (D z*y-D y*z)/(u*y-z*v),(u*D y-v*D z)/(u*y-z*v),⟨?_,?_⟩,⟨?_,?_⟩⟩
  all_goals
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,←add_div,eq_div_iff e]
    ring

theorem energy_formula (i : Rates D a b c d u z) (j : Rates D a b c d v y) :
    form (p0 w k a c) (p1 w k a b c d) (p2 w k b d) u z v y=energy D w k u z v y := by
  rw [energy,form,p0,p1,p2,i.first,i.last,j.first,j.last]
  ring

theorem equations (g : Medium D L w k r) (m : Signal D L w u z) (n : Signal D L w v y)
    (det : u*y-z*v≠0) (i : Rates D a b c d u z) (j : Rates D a b c d v y)
    (A : Null D L w (inner r u z u z)) (B : Null D L w (inner r v y v y))
    (o : inner r u z v y=0)
    (h : (4*a-4*d-k)*w*(d+k*a)=4*(c-w*b)*(w*b+k*c)) : Equations w k a (w*b) c d := by
  have t : Null D L w (inner r u z v y) := by simp [Null,o]
  obtain ⟨p,q,s⟩ := erase det
    ((energy_formula i i).trans (reduce_wave g m m A))
    ((energy_formula i j).trans (reduce_wave g m n t))
    ((energy_formula j j).trans (reduce_wave g n n B))
  unfold p0 at p
  unfold p1 at q
  unfold p2 at s
  refine ⟨?_,?_,?_,h⟩
  · linear_combination p/4
  · linear_combination q/2
  linear_combination w*s

end Cross.Axial
