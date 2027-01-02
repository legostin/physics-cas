module

public import PhysicsCAS.AxialTrace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1800000
@[expose] public section
noncomputable section
namespace Cross.Axial

variable {K : Type*} [Field K] [CharZero K]

/-! The normalized first-order Maxwell equations reduce both
scalar wave equations to one quadratic form. -/

structure Medium (D L : Op K) (w k r : K) : Prop extends Flow D L w k where
  dl : Function.Commute D L
  lw : L w=0
  ratio : w*r=k
  dr : D r=r*k/2
  lr : L r=0

structure Signal (D L : Op K) (w u z : K) : Prop where
  lu : L u=D z
  lz : L z=w*D u

def Null (D L : Op K) (w t : K) := w*D (D t)=L (L t)
def inner (r u z v y : K) := u*v+r*(z*y)

def energy (D : Op K) (w k u z v y : K) :=
    4*(1-k)*(w*D u*D v-D z*D y) - 2*w*(u*D v+v*D u)
      + 2*k^2*(z*D y+y*D z) + k^2*(k+1)*z*y

variable {D L : Op K} {w k r a b c d u z v y : K}

theorem Medium.nr (g : Medium D L w k r) : r≠0 :=
  fun i => g.nk (by rw [←g.ratio,i,mul_zero])

theorem Medium.ddr (g : Medium D L w k r) : D (D r)=r*k*(k+1)/2 := by
  rw [g.dr,D.leibniz_div_const _ _ (dn _ 2),smul_eq_mul,dprod,g.dr,g.dk]
  ring

theorem Signal.llu (m : Signal D L w u z) (g : Medium D L w k r) :
    L (L u)=w*(D u+D (D u)) := by
  rw [m.lu,←g.dl,m.lz,dprod,g.dw,mul_add]

theorem Signal.llz (m : Signal D L w u z) (g : Medium D L w k r) :
    L (L z)=w*D (D z) := by
  rw [m.lz,dprod,g.lw,zero_mul,zero_add,←g.dl,m.lu]

theorem reduce_wave (g : Medium D L w k r) (m : Signal D L w u z) (n : Signal D L w v y)
    (p : Null D L w (inner r u z v y)) : energy D w k u z v y=0 := by
  have t : L (L r)=0 := by rw [g.lr,map_zero]
  unfold Null inner at p
  rw [map_add D,dprod D,dprod D,dprod D,map_add L,dprod L,dprod L,dprod L] at p
  simp only [map_add,dprod,g.ddr,t,m.llu g,n.llu g,m.llz g,n.llz g] at p
  rw [g.dr,g.lr,m.lu,m.lz,n.lu,n.lz] at p
  unfold energy
  linear_combination 2*p +
    (4*(w*D u*D v-D z*D y)-2*k*(z*D y+y*D z)-k*(k+1)*z*y)*g.ratio

end Cross.Axial
