module

public import PhysicsCAS.CrossRoots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace Cross.Duo

variable {K : Type*} [Field K] [CharZero K]

/-! Two planar Maxwell squares with independent scalar waves.
The weights x,y are the RECIPROCALS of the scalars.
D acts along the first profile and E along the second. -/

def invWave (D E : Op K) (x : K) := x*D (E x)=2*D x*E x
def mv (x y a d : K) := x*a^2+y*d^2
def side (x y a b d e : K) := x*a*b+y*d*e
def mid (x y a b c d e f : K) := x*(a*c+2*b^2)+y*(d*f+2*e^2)

structure Shape (D E : Op K) (a b c d e f x y : K) : Prop where
  swap : Function.Commute D E
  nx : x≠0
  ny : y≠0
  da : E a=0
  db : E b=0
  dc : D c=0
  dd : E d=0
  de : E e=0
  df : D f=0
  fb : D b=0
  fe : D e=0
  up : D (mv x y a d)≠0
  down : E (mv x y c f)≠0
  off : E (mv x y a d)=0
  away : D (mv x y c f)=0
  k : D (side x y a b d e)=0
  l : E (side x y a b d e)=0
  n : E (side x y c b f e)=0
  o : D (side x y c b f e)=0
  m : D (mid x y a b c d e f)=0
  r : E (mid x y a b c d e f)=0

structure Settings (D E : Op K) (a b c d e f x y : K) : Prop
    extends Shape D E a b c d e f x y where
  wx : invWave D E x
  wy : invWave D E y

variable {D E : Op K} {a b c d e f x y : K}

theorem invWave.flip (h : invWave D E x) (j : Function.Commute D E) : invWave E D x := by
  unfold invWave at *
  rw [←j x,h]
  ring

theorem Shape.flip (s : Shape D E a b c d e f x y) :
    Shape E D c b a f e d x y := by
  have h : mid x y c b a f e d=mid x y a b c d e f := by unfold mid;ring
  exact ⟨s.swap.symm,s.nx,s.ny,
    s.dc,s.fb,s.da,s.df,s.fe,s.dd,s.db,s.de,
    s.down,s.up,s.away,s.off,s.n,s.o,s.k,s.l,
    by rw [h,s.r],by rw [h,s.m]⟩

theorem Shape.exchange (s : Shape D E a b c d e f x y) :
    Shape D E d e f a b c y x := by
  have i (z t : K) : mv y x t z=mv x y z t := add_comm _ _
  have j (z t : K) : side y x t e z b=side x y z b t e := add_comm _ _
  have g : mid y x d e f a b c=mid x y a b c d e f := add_comm _ _
  exact ⟨s.swap,s.ny,s.nx,
    s.dd,s.de,s.df,s.da,s.db,s.dc,s.fe,s.fb,
    by rw [i];exact s.up,by rw [i];exact s.down,
    by rw [i,s.off],by rw [i,s.away],
    by rw [j,s.k],by rw [j,s.l],by rw [j,s.n],by rw [j,s.o],
    by rw [g,s.m],by rw [g,s.r]⟩

theorem Shape.block (s : Shape D E a b c d e f x y) :
    E x*a^2 + E y*d^2 = 0 := by
  simpa only [mv,map_add,dprod,dsq,s.da,s.dd,mul_zero,add_zero] using s.off

theorem Shape.stop (s : Shape D E a b c d e f x y) :
    E x*a*b + E y*d*e = 0 := by
  simpa only [side,map_add,dprod,s.da,s.dd,s.db,s.de,mul_zero,add_zero] using s.l

theorem Shape.moves (s : Shape D E a b c d e f x y)
    (i : D x=0) (j : D y=0) : D a≠0 ∨ D d≠0 := by
  by_contra! h
  apply s.up
  simp only [mv,map_add,dprod,dsq,i,j,h.1,h.2,mul_zero,zero_mul,add_zero]

theorem Settings.flip (s : Settings D E a b c d e f x y) :
    Settings E D c b a f e d x y :=
  ⟨s.toShape.flip,s.wx.flip s.swap,s.wy.flip s.swap⟩

theorem Settings.exchange (s : Settings D E a b c d e f x y) :
    Settings D E d e f a b c y x :=
  ⟨s.toShape.exchange,s.wy,s.wx⟩

theorem zero_inverse (D : Op K) {z : K} (h : D z=0) : D z⁻¹=0 := by
  rw [←one_div]
  exact ddiv D D.map_one_eq_zero h

end Cross.Duo
