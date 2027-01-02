module

public import PhysicsCAS.CrossRoots
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1200000
@[expose] public section
noncomputable section
namespace Cross

variable {K : Type*} [Field K] [CharZero K]

/-! The two shared-scalar squares criterion, and a two-product
upper bound which never needs any extraction of roots. -/

variable {F : Frame K} {Q : Sky K} {A B : Ray K} {s : K}

def combine (a b : K) (A B : Ray K) : Ray K :=
  ⟨a*A.a+b*B.a,a*A.b+b*B.b,a*A.c+b*B.c⟩

def add (Q R : Sky K) : Sky K :=
  ⟨Q.p+R.p,Q.k+R.k,Q.m+R.m,Q.n+R.n,Q.q+R.q⟩

def mul (s : K) (Q : Sky K) : Sky K :=
  ⟨s*Q.p,s*Q.k,s*Q.m,s*Q.n,s*Q.q⟩

def square (A : Ray K) := product A A

def Pair (F : Frame K) (Q : Sky K) :=
  ∃ (A B : Ray K) (s : K), Maxwell F A ∧ Maxwell F B ∧ s ≠ 0 ∧
    add (square A) (square B) = mul s Q

def UnitPair (F : Frame K) (Q : Sky K) :=
  ∃ A B, Maxwell F A ∧ Maxwell F B ∧ add (square A) (square B) = Q

def TwoProducts (F : Frame K) (Q : Sky K) :=
  ∃ A B C D, Maxwell F A ∧ Maxwell F B ∧ Maxwell F C ∧ Maxwell F D ∧
    add (product A B) (product C D) = Q

theorem Maxwell.combine {a b : K} (r : Maxwell F A) (t : Maxwell F B)
    (x : Fixed F a) (y : Fixed F b) : Maxwell F (Cross.combine a b A B) := by
  constructor <;> simp only [Cross.combine,map_add,dprod,x.u,x.v,x.l,x.r,
    y.u,y.v,y.l,y.r,zero_mul,zero_add,r.first,r.second,r.third,r.fourth,
    t.first,t.second,t.third,t.fourth]

theorem Maxwell.constants (x y z : K) (a : Fixed F x) (b : Fixed F y)
    (c : Fixed F z) : Maxwell F ⟨x,y,z⟩ := by
  constructor <;> simp only [a.l,a.v,b.u,b.l,b.r,b.v,c.u,c.r]

theorem Fixed.zero (F : Frame K) : Fixed F 0 :=
  ⟨map_zero _,map_zero _,map_zero _,map_zero _⟩

omit [Field K] [CharZero K] in
@[ext] theorem Sky.ext {X Y : Sky K} (a : X.p=Y.p) (b : X.k=Y.k)
    (c : X.m=Y.m) (d : X.n=Y.n) (e : X.q=Y.q) : X=Y := by
  cases X
  cases Y
  simp_all

omit [CharZero K] in
theorem match_iff : Match Q A B s ↔ s≠0 ∧ product A B = mul s Q := by
  simp only [product,mul]
  constructor
  · intro h
    rw [h.p,h.k,h.m,h.n,h.q]
    exact ⟨h.nz,rfl⟩
  rintro ⟨n,r⟩
  exact ⟨n,congrArg Sky.p r,congrArg Sky.k r,congrArg Sky.m r,
    congrArg Sky.n r,congrArg Sky.q r⟩

omit [CharZero K] in
theorem mix_pair (A B : Ray K) {i : K} (j : i^2 = -1) :
    product (combine 1 i A B) (combine 1 (-i) A B) =
      add (square A) (square B) := by
  apply Sky.ext <;> simp only [product,square,combine,add]
  · linear_combination -B.a^2*j
  · linear_combination -2*B.a*B.b*j
  · linear_combination -(2*B.a*B.c+4*B.b^2)*j
  · linear_combination -2*B.b*B.c*j
  linear_combination -B.c^2*j

theorem Pair.mixed {i : K} (h : Pair F Q) (f : Fixed F i) (j : i^2 = -1) :
    Mixed F Q := by
  obtain ⟨A,B,s,a,b,n,t⟩ := h
  refine ⟨_,_,s,a.combine b (Fixed.one F) f,a.combine b (Fixed.one F) f.neg,
    match_iff.mpr ⟨n,?_⟩⟩
  rw [mix_pair _ _ j,t]

theorem pair_mix (A B : Ray K) {i : K} (j : i^2 = -1) :
    add (square (combine (1/2) (1/2) A B))
      (square (combine (i/2) (-i/2) A B)) = product A B := by
  apply Sky.ext <;> simp only [product,square,combine,add]
  · linear_combination (A.a-B.a)^2*j/4
  · linear_combination (A.a-B.a)*(A.b-B.b)*j/2
  · linear_combination ((A.a-B.a)*(A.c-B.c)+2*(A.b-B.b)^2)*j/2
  · linear_combination (A.b-B.b)*(A.c-B.c)*j/2
  linear_combination (A.c-B.c)^2*j/4

theorem Fixed.two (F : Frame K) : Fixed F 2 := by
  constructor <;> apply dn

theorem UnitMixed.pair {i : K} (h : UnitMixed F Q) (f : Fixed F i) (j : i^2 = -1) :
    UnitPair F Q := by
  obtain ⟨A,B,a,b,m⟩ := h
  have o := (Fixed.one F).div (Fixed.two F)
  have k := Fixed.two F
  refine ⟨_,_,a.combine b o o,a.combine b (f.div k) (f.neg.div k),?_⟩
  rw [pair_mix _ _ j,(match_iff.mp m).2]
  apply Sky.ext <;> simp [mul]

theorem UnitPair.pair (u : UnitPair F Q) : Pair F Q := by
  obtain ⟨A,B,a,b,h⟩ := u
  refine ⟨A,B,1,a,b,one_ne_zero,?_⟩
  rw [h]
  apply Sky.ext <;> simp [mul]

theorem pair_iff (h : Travel F Q) {i : K} (f : Fixed F i) (j : i^2 = -1) :
    Pair F Q ↔ Pure Q ∧ Roots F Q := by
  constructor
  · exact fun t => (recognize h).mp (t.mixed f j)
  rintro ⟨p,t⟩
  exact ((t.realize h p).pair f j).pair

theorem two_products (h : Travel F Q) : TwoProducts F Q := by
  have z := Fixed.zero F
  have o := Fixed.one F
  refine ⟨⟨Q.p,Q.k,Q.m⟩,⟨1,0,0⟩,⟨0,Q.n,Q.q⟩,⟨0,0,1⟩,
    ?_,Maxwell.constants _ _ _ o z z,?_,Maxwell.constants _ _ _ z z o,?_⟩
  · constructor <;> simp only [h.lp,h.vp,h.k.u,h.k.l,h.k.v,h.k.r,h.m.u,h.m.r]
  · constructor <;> simp only [map_zero,h.rq,h.uq,h.n.u,h.n.l,h.n.v,h.n.r]
  apply Sky.ext <;> simp [product,add]

end Cross
