module

public import PhysicsCAS.CrossVector
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1200000
@[expose] public section
noncomputable section
namespace Cross

variable {K : Type*} [Field K] [CharZero K]

/-! A trace-free symmetric three-tensor in Cartesian coordinates.
The product is the symmetric trace-free part of the vector product. -/

def tensor (i : K) (Q : Sky K) : Vec (Vec K) :=
  ⟨⟨Q.p+Q.q+Q.m/3,i*(Q.p-Q.q),-i*(Q.k+Q.n)⟩,
    ⟨i*(Q.p-Q.q),-Q.p-Q.q+Q.m/3,Q.k-Q.n⟩,
    ⟨-i*(Q.k+Q.n),Q.k-Q.n,-2*Q.m/3⟩⟩

def stf (T : Vec (Vec K)) :=
  T.x.y=T.y.x ∧ T.x.z=T.z.x ∧ T.y.z=T.z.y ∧ T.x.x+T.y.y+T.z.z=0

def pack (i : K) (T : Vec (Vec K)) : Sky K :=
  ⟨(T.x.x-T.y.y-2*i*T.x.y)/4,(i*T.x.z+T.y.z)/2,-3*T.z.z/2,
    (i*T.x.z-T.y.z)/2,(T.x.x-T.y.y+2*i*T.x.y)/4⟩

def dot (V W : Vec K) := V.x*W.x+V.y*W.y+V.z*W.z

def traceFree (V W : Vec K) : Vec (Vec K) :=
  ⟨⟨V.x*W.x-dot V W/3,(V.x*W.y+V.y*W.x)/2,(V.x*W.z+V.z*W.x)/2⟩,
    ⟨(V.x*W.y+V.y*W.x)/2,V.y*W.y-dot V W/3,(V.y*W.z+V.z*W.y)/2⟩,
    ⟨(V.x*W.z+V.z*W.x)/2,(V.y*W.z+V.z*W.y)/2,V.z*W.z-dot V W/3⟩⟩

variable {i : K}

omit [Field K] [CharZero K] in
theorem vec_ext {U V : Vec K} (a : U.x=V.x) (b : U.y=V.y) (c : U.z=V.z) :
    U=V := by
  cases U
  cases V
  simp_all

theorem tensor_stf (i : K) (Q : Sky K) : stf (tensor i Q) := by
  simp only [stf,tensor,true_and]
  ring

theorem pack_tensor (j : i^2= -1) (Q : Sky K) :
    pack i (tensor i Q) = Q := by
  apply Sky.ext <;> simp only [tensor,pack]
  · linear_combination -(Q.p-Q.q)*j/2
  · linear_combination -(Q.k+Q.n)*j/2
  · ring
  · linear_combination -(Q.k+Q.n)*j/2
  linear_combination (Q.p-Q.q)*j/2

theorem tensor_pack (j : i^2= -1) (T : Vec (Vec K)) (h : stf T) :
    tensor i (pack i T)=T := by
  obtain ⟨a,b,c,t⟩ := h
  apply vec_ext <;> apply vec_ext <;> simp only [tensor,pack,←a,←b,←c]
  · linear_combination -t/2
  · linear_combination -T.x.y*j
  · linear_combination -T.x.z*j
  · linear_combination -T.x.y*j
  · linear_combination -t/2
  · ring
  · linear_combination -T.x.z*j
  · ring
  ring

omit [CharZero K] in
theorem dot_vector (j : i^2= -1) (A B : Ray K) :
    dot (vector i A) (vector i B) = 2*(A.a*B.c+A.c*B.a-2*A.b*B.b) := by
  simp only [dot,vector]
  linear_combination ((A.a-A.c)*(B.a-B.c)+4*A.b*B.b)*j

theorem tensor_product (j : i^2= -1) (A B : Ray K) :
    tensor i (product A B)=traceFree (vector i A) (vector i B) := by
  apply vec_ext <;> apply vec_ext <;> simp only [tensor,traceFree,dot_vector j,product] <;>
    simp only [vector]
  · ring
  · ring
  · ring
  · ring
  · linear_combination -(A.a-A.c)*(B.a-B.c)*j
  · linear_combination ((A.a-A.c)*B.b+A.b*(B.a-B.c))*j
  · ring
  · linear_combination ((A.a-A.c)*B.b+A.b*(B.a-B.c))*j
  linear_combination -4*A.b*B.b*j

end Cross
