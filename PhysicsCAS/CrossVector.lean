module

public import PhysicsCAS.CrossPairs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1200000
@[expose] public section
noncomputable section
namespace Cross

variable {K : Type*} [Field K] [CharZero K]

/-! Explicit change of variables from div and curl to a fixed spin dyad.
Units have wave speed one. The complex vector represents E + i B. -/

structure Vec (K : Type*) where
  x : K
  y : K
  z : K

def vector (i : K) (A : Ray K) : Vec K :=
  ⟨A.a+A.c,i*(A.a-A.c),-2*i*A.b⟩

def decode (i : K) (V : Vec K) : Ray K :=
  ⟨(V.x-i*V.y)/2,i*V.z/2,(V.x+i*V.y)/2⟩

variable (F : Frame K) (i : K)

def Dt (x : K) := F.u x + F.v x
def Dz (x : K) := F.v x - F.u x
def Dx (x : K) := i*(F.r x - F.l x)
def Dy (x : K) := -(F.r x + F.l x)

structure EM (V : Vec K) : Prop where
  div : Dx F i V.x + Dy F V.y + Dz F V.z = 0
  ex : Dt F V.x + i*(Dy F V.z-Dz F V.y) = 0
  ey : Dt F V.y + i*(Dz F V.x-Dx F i V.z) = 0
  ez : Dt F V.z + i*(Dx F i V.y-Dy F V.x) = 0

variable {i F}

theorem vector_decode (j : i^2= -1) (V : Vec K) : vector i (decode i V) = V := by
  cases V with
  | mk x y z =>
    simp only [vector,decode,Vec.mk.injEq]
    exact ⟨by ring,by linear_combination -y*j,by linear_combination -z*j⟩

theorem decode_vector (j : i^2= -1) (A : Ray K) : decode i (vector i A)=A := by
  cases A with
  | mk a b c =>
    simp only [vector,decode,Ray.mk.injEq]
    exact ⟨by linear_combination -(a-c)*j/2,by linear_combination -b*j,
      by linear_combination (a-c)*j/2⟩

theorem em_iff (f : Fixed F i) (j : i^2= -1) (A : Ray K) :
    EM F i (vector i A) ↔ Maxwell F A := by
  have nz : i≠0 := fun e => by rw [e] at j; norm_num at j
  have div : Dx F i (vector i A).x + Dy F (vector i A).y + Dz F (vector i A).z =
      2*i*((F.r A.c-F.v A.b)-(F.l A.a-F.u A.b)) := by
    simp only [vector,Dx,Dy,Dz,map_add,map_sub,map_neg,dprod,dn,f.u,f.v,f.r,f.l]
    ring
  have ex : Dt F (vector i A).x + i*(Dy F (vector i A).z-Dz F (vector i A).y) =
      -2*((F.l A.b-F.u A.c)+(F.r A.b-F.v A.a)) := by
    simp only [vector,Dt,Dy,Dz,map_add,map_sub,map_neg,dprod,dn,f.u,f.v,f.r,f.l]
    linear_combination (2*(F.r A.b+F.l A.b)-
      ((F.v A.a-F.v A.c)-(F.u A.a-F.u A.c)))*j
  have ey : Dt F (vector i A).y + i*(Dz F (vector i A).x-Dx F i (vector i A).z) =
      2*i*((F.l A.b-F.u A.c)-(F.r A.b-F.v A.a)) := by
    simp only [vector,Dt,Dx,Dz,map_add,map_sub,map_neg,dprod,dn,f.u,f.v,f.r,f.l]
    linear_combination 2*i*(F.r A.b-F.l A.b)*j
  have ez : Dt F (vector i A).z + i*(Dx F i (vector i A).y-Dy F (vector i A).x) =
      2*i*((F.l A.a-F.u A.b)+(F.r A.c-F.v A.b)) := by
    simp only [vector,Dt,Dx,Dy,map_add,map_sub,map_neg,dprod,dn,f.u,f.v,f.r,f.l]
    linear_combination i*((F.r A.a-F.r A.c)-(F.l A.a-F.l A.c))*j
  constructor
  · rintro ⟨d,x,y,z⟩
    rw [div] at d
    rw [ex] at x
    rw [ey] at y
    rw [ez] at z
    have n := mul_ne_zero (show (2:K)≠0 by norm_num) nz
    replace d := (mul_eq_zero.mp d).resolve_left n
    replace y := (mul_eq_zero.mp y).resolve_left n
    replace z := (mul_eq_zero.mp z).resolve_left n
    constructor
    · linear_combination (z-d)/2
    · linear_combination y/2-x/4
    · linear_combination (z+d)/2
    linear_combination -y/2-x/4
  intro h
  constructor <;> simp only [div,ex,ey,ez,h.first,h.second,h.third,h.fourth] <;> ring

end Cross
