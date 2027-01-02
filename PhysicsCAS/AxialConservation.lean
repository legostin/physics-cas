module

public import PhysicsCAS.AxialEnergy
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1800000
@[expose] public section
noncomputable section
namespace Cross.Axial

variable {K : Type*} [Field K] [CharZero K]

/-! Two solutions of the normalized Maxwell system cannot be
orthogonal in the required metric and both have wave norms. -/

variable {D L : Op K} {w k r a b c d u z v y : K}

theorem compatible (g : Medium D L w k r) (m : Signal D L w u z) (n : Signal D L w v y)
    (i : Rates D a b c d u z) (j : Rates D a b c d v y)
    (nz : z≠0) (ny : y≠0) (o : inner r u z v y=0) :
    (4*a-4*d-k)*w*(d+k*a)=4*(c-w*b)*(w*b+k*c) := by
  unfold inner at o
  have p := congrArg D o
  have q := congrArg L o
  simp only [map_add,dprod,map_zero,m.lu,m.lz,n.lu,n.lz,i.first,i.last,
    j.first,j.last,g.dr,g.lr] at p q
  have s : 2*(b+r*c)*(u*y+z*v)=(4*a-4*d-k)*r*z*y := by
    linear_combination 2*p-4*a*o
  have t : (d+w*r*a)*(u*y+z*v)=2*r*(c-w*b)*z*y := by
    linear_combination q-2*c*o
  rw [←g.ratio] at s ⊢
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero g.nr nz) ny)
  linear_combination -w*(d+w*r*a)*s+2*w*(b+r*c)*t

theorem trace_rate (g : Medium D L w k r) (m : Signal D L w u z) (n : Signal D L w v y)
    (det : u*y-z*v≠0) (i : Rates D a b c d u z) (j : Rates D a b c d v y) :
    D (w*b+c)=L (a+d) := by
  have h : D (u*y-z*v)=(a+d)*(u*y-z*v) := by
    rw [map_sub,dprod,dprod,i.first,i.last,j.first,j.last]
    ring
  have t : L (u*y-z*v)=(w*b+c)*(u*y-z*v) := by
    rw [map_sub,dprod,dprod,m.lu,m.lz,n.lu,n.lz,i.first,i.last,j.first,j.last]
    ring
  have e := g.dl (u*y-z*v)
  rw [t,h,dprod,dprod,h,t] at e
  apply mul_right_cancel₀ det
  linear_combination e

theorem no_pair (g : Medium D L w k r) (m : Signal D L w u z) (n : Signal D L w v y)
    (det : u*y-z*v≠0) (nz : z≠0) (ny : y≠0)
    (A : Null D L w (inner r u z u z)) (B : Null D L w (inner r v y v y))
    (o : inner r u z v y=0) : False := by
  obtain ⟨a,b,c,d,i,j⟩ := rate_choose D det
  exact incompatible g.toFlow (equations g m n det i j A B o
    (compatible g m n i j nz ny o)) (trace_rate g m n det i j)

end Cross.Axial
