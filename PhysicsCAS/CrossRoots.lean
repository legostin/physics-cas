module

public import PhysicsCAS.CrossRigid
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1200000
@[expose] public section
noncomputable section
namespace Cross

variable {K : Type*} [Field K] [CharZero K]

/-! An exact recognition result in the original differential field.
Existence of roots is a separate issue from the three forbidden coefficients. -/

variable {F : Frame K} {Q : Sky K} {A B : Ray K} {s : K}

def Roots (F : Frame K) (Q : Sky K) :=
  ∃ t a c : K, Fixed F t ∧ t≠0 ∧ Q.p=t*a^2 ∧ Q.q= -t*c^2

def Mixed (F : Frame K) (Q : Sky K) :=
  ∃ (A B : Ray K) (s : K), Maxwell F A ∧ Maxwell F B ∧ Match Q A B s

def UnitMixed (F : Frame K) (Q : Sky K) :=
  ∃ A B, Maxwell F A ∧ Maxwell F B ∧ Match Q A B 1

theorem Fixed.div {x y : K} (h : Fixed F x) (i : Fixed F y) :
    Fixed F (x/y) :=
  ⟨ddiv _ h.u i.u,ddiv _ h.v i.v,ddiv _ h.l i.l,ddiv _ h.r i.r⟩

theorem Fixed.neg {x : K} (h : Fixed F x) : Fixed F (-x) := by
  constructor <;> simp only [map_neg,h.u,h.v,h.l,h.r,neg_zero]

theorem Fixed.one (F : Frame K) : Fixed F 1 :=
  ⟨F.u.map_one_eq_zero,F.v.map_one_eq_zero,F.l.map_one_eq_zero,F.r.map_one_eq_zero⟩

theorem Match.roots (h : Travel F Q) (r : Maxwell F A) (t : Maxwell F B)
    (g : Match Q A B s) : Roots F Q := by
  obtain ⟨i,j,_,_⟩ := g.ray h
  obtain ⟨pure,fix,_,⟨a,u,x⟩,⟨_,v,y⟩⟩ := rigid h r t g
  have m := g.m
  rw [a,mul_zero,zero_mul,add_zero,pure.2.1,mul_zero] at m
  have f := g.m
  rw [a,mul_zero,zero_mul,add_zero] at f
  have c := (cancellation h i g.nz fix g.p g.q f u.1 v.1 x.1 y.1).2
  have z : Fixed F (B.a/A.a) := by
    refine ⟨?_,ddiv _ v.1 u.1,ddiv _ v.2.1 u.2.1,ddiv _ v.2.2 u.2.2⟩
    rw [Derivation.leibniz_div,smul_eq_mul,smul_eq_mul,smul_eq_mul,←c,mul_comm (F.u A.a),
      sub_self,mul_zero]
  have sn := g.nz
  refine ⟨(B.a/A.a)/s,A.a,A.c,z.div fix,div_ne_zero (div_ne_zero j i) sn,?_,?_⟩
  · field_simp
    linear_combination -g.p
  field_simp
  linear_combination A.c*m - A.a*g.q

theorem square_silent {p x b : K} {D : Op K} (h : p=b*x^2) (n : p ≠ 0)
    (dp : D p=0) (db : D b=0) : D x=0 := by
  have a : b≠0 := fun j => n (by rw [h,j,zero_mul])
  have i : x≠0 := fun j => n (by rw [h,j]; ring)
  have e := congrArg D h
  rw [dp,dprod,db,dsq] at e
  apply mul_left_cancel₀ (mul_ne_zero a i)
  rw [mul_zero]
  linear_combination -e/2

theorem Travel.right (h : Travel F Q) {t a : K} (i : Fixed F t)
    (p : Q.p=t*a^2) : RightMoving F a :=
  ⟨square_silent p h.p h.vp i.v,square_silent p h.p h.lp i.l,
    square_silent p h.p h.rp i.r⟩

theorem Travel.left (h : Travel F Q) {t c : K} (i : Fixed F t)
    (q : Q.q=t*c^2) : LeftMoving F c :=
  ⟨square_silent q h.q h.uq i.u,square_silent q h.q h.lq i.l,
    square_silent q h.q h.rq i.r⟩

theorem Maxwell.flat {a c : K} (x : RightMoving F a) (y : LeftMoving F c) :
    Maxwell F ⟨a,0,c⟩ := by
  constructor <;> simp only [x.1,x.2.1,y.1,y.2.2,map_zero]

theorem Roots.realize (h : Travel F Q) (pure : Pure Q) (g : Roots F Q) :
    UnitMixed F Q := by
  obtain ⟨t,a,c,f,_,p,q⟩ := g
  obtain ⟨k,m,n⟩ := pure
  have i := h.right f p
  have j := h.left f.neg q
  refine ⟨⟨a,0,c⟩,⟨t*a,0,-t*c⟩,Maxwell.flat i j,?_,?_⟩
  · apply Maxwell.flat
    · simp only [RightMoving,dprod,f.v,f.l,f.r,i.1,i.2.1,i.2.2,zero_mul,mul_zero,add_zero,true_and]
    simp only [LeftMoving,dprod,f.neg.u,f.neg.l,f.neg.r,j.1,j.2.1,j.2.2,zero_mul,mul_zero,
      add_zero,true_and]
  constructor
  · exact one_ne_zero
  all_goals simp only [k,m,n,p,q]; ring

theorem recognize (h : Travel F Q) : Mixed F Q ↔ Pure Q ∧ Roots F Q := by
  constructor
  · rintro ⟨A,B,s,a,b,g⟩
    exact ⟨(rigid h a b g).pure,g.roots h a b⟩
  rintro ⟨p,g⟩
  obtain ⟨A,B,a,b,t⟩ := g.realize h p
  exact ⟨A,B,1,a,b,t⟩

theorem no_single (h : Travel F Q) (r : Maxwell F A) : ¬Match Q A A s := by
  intro g
  have j := rigid h r r g
  have m := g.m
  rw [j.pure.2.1,j.first.1,mul_zero,mul_zero,add_zero] at m
  obtain ⟨a,_,c,_⟩ := g.ray h
  exact mul_ne_zero a c (by linear_combination m/2)

end Cross
