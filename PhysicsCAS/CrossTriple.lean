module

public import PhysicsCAS.CrossConstant
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1200000
@[expose] public section
noncomputable section
namespace Cross

variable {K : Type*} [Field K] [CharZero K]

/-! Three squares with unit scalar suffice after adjoining square
roots. Handle the degenerate middle coefficients without dividing by zero. -/

variable {F : Frame K} {Q : Sky K} {A B C : Ray K}

def Triple (F : Frame K) (Q : Sky K) :=
  ∃ A B C, Maxwell F A ∧ Maxwell F B ∧ Maxwell F C ∧
    add (add (square A) (square B)) (square C) = Q

theorem triple_product (h : HasRoots K) (r : Maxwell F A)
    (t : Maxwell F B) (v : Maxwell F C) (e : add (product A B) (square C)=Q) :
    Triple F Q := by
  obtain ⟨i,f,j⟩ := Fixed.imaginary F h
  have k := Fixed.two F
  have o := (Fixed.one F).div k
  refine ⟨_,_,C,r.combine t o o,r.combine t (f.div k) (f.neg.div k),v,?_⟩
  rw [pair_mix _ _ j,e]

theorem right_square (g : Travel F Q) {p : K} (k : Fixed F p)
    (h : HasRoots K) : ∃ a, Maxwell F ⟨a,0,0⟩ ∧ a^2=Q.p-p := by
  obtain ⟨a,j⟩ := h (Q.p-p)
  refine ⟨a,Maxwell.flat ?_ (by simp [LeftMoving]),j⟩
  exact ⟨root_lock _ j (by rw [map_sub,g.vp,k.v,sub_zero]),
    root_lock _ j (by rw [map_sub,g.lp,k.l,sub_zero]),
    root_lock _ j (by rw [map_sub,g.rp,k.r,sub_zero])⟩

theorem left_square (g : Travel F Q) {q : K} (k : Fixed F q)
    (h : HasRoots K) : ∃ c, Maxwell F ⟨0,0,c⟩ ∧ c^2=Q.q-q := by
  obtain ⟨c,j⟩ := h (Q.q-q)
  refine ⟨c,Maxwell.flat (by simp [RightMoving]) ?_,j⟩
  exact ⟨root_lock _ j (by rw [map_sub,g.uq,k.u,sub_zero]),
    root_lock _ j (by rw [map_sub,g.lq,k.l,sub_zero]),
    root_lock _ j (by rw [map_sub,g.rq,k.r,sub_zero])⟩

theorem edge (g : Travel F Q) (h : HasRoots K)
    (m : Q.m=0) (n : Q.k*Q.n=0) : Triple F Q := by
  have z := Fixed.zero F
  have o := Fixed.one F
  rcases mul_eq_zero.mp n with x|x
  · obtain ⟨a,k,f⟩ := right_square g z h
    have l : Maxwell F ⟨0,Q.n,Q.q⟩ := by
      constructor <;> simp only [map_zero,g.rq,g.uq,g.n.u,g.n.l,g.n.v,g.n.r]
    apply triple_product h l (Maxwell.constants _ _ _ z z o) k
    apply Sky.ext <;> simp [add,product,square,m,x,←sq,f]
  obtain ⟨c,k,f⟩ := left_square g z h
  have l : Maxwell F ⟨Q.p,Q.k,0⟩ := by
    constructor <;> simp only [map_zero,g.lp,g.vp,g.k.u,g.k.l,g.k.v,g.k.r]
  apply triple_product h l (Maxwell.constants _ _ _ o z z) k
  apply Sky.ext <;> simp [add,product,square,m,x,←sq,f]

theorem three (g : Travel F Q) (h : HasRoots K) : Triple F Q := by
  by_cases d : Q.m=0 ∧ Q.k*Q.n=0
  · exact edge g h d.1 d.2
  obtain ⟨a,b,c,x,y,z,k,n,m⟩ := middle g h d
  obtain ⟨t,r,p⟩ := right_square g x.sq h
  obtain ⟨w,l,q⟩ := left_square g z.sq h
  refine ⟨_,_,_,r,l,Maxwell.constants _ _ _ x y z,?_⟩
  apply Sky.ext <;> simp only [add,product,square]
  · linear_combination p
  · linear_combination k
  · linear_combination m
  · linear_combination n
  linear_combination q

end Cross
