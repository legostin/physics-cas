module

public import PhysicsCAS.DuoNoMiddle
public import PhysicsCAS.CrossPairs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace Cross.Duo

variable {K : Type*} [Field K] [CharZero K]

/-! If the two Maxwell fields are planar, the reciprocals of
any independent denominators must inherit that same symmetry. -/

def Plane (F : Frame K) (A : Ray K) :=
  RightMoving F A.a ∧ Fixed F A.b ∧ LeftMoving F A.c

def Blend (Q : Sky K) (A B : Ray K) (x y : K) :=
  add (mul x (square A)) (mul y (square B))=Q

def Quiet (D : Op K) (Q : Sky K) :=
  D Q.p=0 ∧ D Q.k=0 ∧ D Q.m=0 ∧ D Q.n=0 ∧ D Q.q=0

variable {F : Frame K} {A B : Ray K} {Q : Sky K} {x y S T : K}

theorem Plane.maxwell (p : Plane F A) : Maxwell F A :=
  ⟨p.1.2.1.trans p.2.1.u.symm,p.2.1.l.trans p.2.2.1.symm,
    p.2.2.2.2.trans p.2.1.v.symm,p.2.1.r.trans p.1.1.symm⟩

theorem quiet_square (D : Op K) (i : D A.a=0) (j : D A.b=0) (k : D A.c=0) :
    Quiet D (square A) := by
  simp only [Quiet,square,product,map_add,dprod,dn,i,j,k,zero_mul,mul_zero,add_zero,and_self]

theorem Plane.left (p : Plane F A) : Quiet F.l (square A) :=
  quiet_square _ p.1.2.1 p.2.1.l p.2.2.2.1

theorem Plane.right (p : Plane F A) : Quiet F.r (square A) :=
  quiet_square _ p.1.2.2 p.2.1.r p.2.2.2.2

omit [CharZero K] in
theorem Blend.swap (u : Blend Q A B x y) : Blend Q B A y x := by
  rw [Blend,←u]
  apply Sky.ext <;> exact add_comm _ _

theorem Blend.silent (h : Travel F Q) (u : Blend Q A B x y) (b : Plane F B)
    (D : Op K) (q : Quiet D Q) (i : Quiet D (square A)) (j : Quiet D (square B)) :
    D x=0 := by
  by_contra d
  have elim {M N V : K} (e : x*M+y*N=V) (v : D V=0) (m : D M=0) (n : D N=0) :
      (D x*y-x*D y)*N=D x*V := by
    have a := congrArg D e
    rw [map_add,dprod,dprod,m,n,v] at a
    linear_combination D x*e - x*a
  obtain ⟨p,k,m,n,r⟩ := q
  obtain ⟨pa,ka,ma,na,ra⟩ := i
  obtain ⟨pb,kb,mb,nb,rb⟩ := j
  have f := elim (congrArg Sky.p u) p pa pb
  have nz : D x*y-x*D y≠0 := fun z => mul_ne_zero d h.p (by rw [←f,z,zero_mul])
  apply no_single (s:=D x/(D x*y-x*D y)) h b.maxwell
  rw [match_iff]
  refine ⟨div_ne_zero d nz,?_⟩
  have lock {Y Z : K} (s : (D x*y-x*D y)*Y=D x*Z) :
      Y=(D x/(D x*y-x*D y))*Z := by field_simp;linear_combination s
  exact Sky.ext (lock f)
    (lock (elim (congrArg Sky.k u) k ka kb))
    (lock (elim (congrArg Sky.m u) m ma mb))
    (lock (elim (congrArg Sky.n u) n na nb))
    (lock (elim (congrArg Sky.q u) r ra rb))

theorem Blend.inherit (h : Travel F Q) (u : Blend Q A B x y)
    (a : Plane F A) (b : Plane F B) : F.l x=0 ∧ F.r x=0 :=
  ⟨u.silent h b _ ⟨h.lp,h.k.l,h.m.l,h.n.l,h.lq⟩ a.left b.left,
    u.silent h b _ ⟨h.rp,h.k.r,h.m.r,h.n.r,h.rq⟩ a.right b.right⟩

end Cross.Duo
