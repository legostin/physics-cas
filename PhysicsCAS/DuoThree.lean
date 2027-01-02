module

public import PhysicsCAS.DuoRank
public import PhysicsCAS.CrossConstant
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace Cross.Duo

variable {K : Type*} [Field K] [CharZero K]

/-! Universal upper constructions with scalar denominators that
depend on at most one phase. For three terms, only one constant
square root is needed. Four terms work over the original field. -/

def Simple (F : Frame K) (s : K) := s≠0 ∧ (RightMoving F s ∨ LeftMoving F s)

def Piece (F : Frame K) (Q : Sky K) :=
  ∃ (A : Ray K) (s : K), Plane F A ∧ Simple F s ∧ mul s⁻¹ (square A)=Q

def Three (F : Frame K) (Q : Sky K) :=
  ∃ A B C, Piece F A ∧ Piece F B ∧ Piece F C ∧ add (add A B) C=Q

def Four (F : Frame K) (Q : Sky K) :=
  ∃ A B C D, Piece F A ∧ Piece F B ∧ Piece F C ∧ Piece F D ∧ add (add A B) (add C D)=Q

def Split (Q : Sky K) := ∃ r, r^2=Q.m^2-8*Q.k*Q.n

variable {F : Frame K} {A B : Ray K} {Q : Sky K} {x y S T : K}

theorem Simple.good (h : Simple F S) : Wave F S ∧ Bounded F.u F.v S := by
  rcases h.2 with ⟨i,_,j⟩|⟨i,_,j⟩
  · exact ⟨by rw [Wave,i,j,map_zero,map_zero],left F.uv i⟩
  exact ⟨by rw [Wave,F.uv,i,j,map_zero,map_zero],right F.uv i⟩

theorem const_piece (i : Plane F A) (j : Fixed F S) (k : S≠0) :
    Piece F (mul S⁻¹ (square A)) := ⟨A,S,i,⟨k,.inl ⟨j.v,j.l,j.r⟩⟩,rfl⟩

theorem plain {a b c : K} (u : RightMoving F a) (v : Fixed F b) (w : LeftMoving F c)
    (j : Fixed F S) (k : S≠0) :
    Piece F (mul S⁻¹ (square ⟨a,b,c⟩)) := const_piece ⟨u,v,w⟩ j k

theorem pure_p (h : Travel F Q) (j : Fixed F S) : Piece F ⟨Q.p-S,0,0,0,0⟩ := by
  have z : Q.p-S≠0 := nonzero (D:=F.u) (by rw [map_sub,j.u,sub_zero];exact h.moves)
  refine ⟨⟨1,0,0⟩,(Q.p-S)⁻¹,⟨?_,Fixed.zero F,?_⟩,⟨inv_ne_zero z,.inl ?_⟩,?_⟩
  · simp [RightMoving]
  · simp [LeftMoving]
  · exact ⟨zero_inverse _ (by rw [map_sub,h.vp,j.v,sub_zero]),
      zero_inverse _ (by rw [map_sub,h.lp,j.l,sub_zero]),
      zero_inverse _ (by rw [map_sub,h.rp,j.r,sub_zero])⟩
  simp [mul,square,product]

theorem pure_q (h : Travel F Q) (j : Fixed F S) : Piece F ⟨0,0,0,0,Q.q-S⟩ := by
  have z : Q.q-S≠0 := nonzero (D:=F.v) (by rw [map_sub,j.v,sub_zero];exact h.other)
  refine ⟨⟨0,0,1⟩,(Q.q-S)⁻¹,⟨?_,Fixed.zero F,?_⟩,⟨inv_ne_zero z,.inr ?_⟩,?_⟩
  · simp [RightMoving]
  · simp [LeftMoving]
  · exact ⟨zero_inverse _ (by rw [map_sub,h.uq,j.u,sub_zero]),
      zero_inverse _ (by rw [map_sub,h.lq,j.l,sub_zero]),
      zero_inverse _ (by rw [map_sub,h.rq,j.r,sub_zero])⟩
  simp [mul,square,product]

theorem split_nonzero (h : Travel F Q) (j : Split Q)
    (n : ¬ (Q.m=0 ∧ Q.k*Q.n=0)) :
    ∃ t, Fixed F t ∧ t≠0 ∧ t^2-Q.m*t+2*Q.k*Q.n=0 := by
  obtain ⟨s,r⟩ := j
  have a := h.m.sq.sub (((Fixed.eight F).mul h.k).mul h.n)
  have g : Fixed F s := ⟨root_lock _ r a.u,root_lock _ r a.v,root_lock _ r a.l,
    root_lock _ r a.r⟩
  by_cases b : (Q.m+s)/2=0
  · refine ⟨(Q.m-s)/2,(h.m.sub g).div (Fixed.two F),?_,by linear_combination r/4⟩
    intro e
    apply n
    have m : Q.m=0 := by linear_combination b+e
    have d : s=0 := by linear_combination b-e
    rw [m,d] at r
    exact ⟨m,by linear_combination r/8⟩
  exact ⟨(Q.m+s)/2,(h.m.add g).div (Fixed.two F),b,by linear_combination r/4⟩

theorem three_split (h : Travel F Q) (j : Split Q)
    (n : ¬ (Q.m=0 ∧ Q.k*Q.n=0)) : Three F Q := by
  obtain ⟨s,r,z,e⟩ := split_nonzero h j n
  refine ⟨_,_,_,pure_p h (h.k.sq.div r),pure_q h (h.n.sq.div r),
    plain ⟨h.k.v,h.k.l,h.k.r⟩ (r.div (Fixed.two F)) ⟨h.n.u,h.n.l,h.n.r⟩ r z,?_⟩
  apply Sky.ext <;> simp only [add,mul,square,product] <;> field_simp
  all_goals first | ring1 | linear_combination 4*e

theorem two_p (h : Travel F Q) (t : Fixed F S) :
    ∃ A B, Piece F A ∧ Piece F B ∧ add A B=⟨Q.p,Q.k,S,0,0⟩ := by
  have four : Fixed F 4 := by constructor <;> apply dn
  have i : RightMoving F (Q.p+1) := by
    simp [RightMoving,h.vp,h.lp,h.rp]
  have j : RightMoving F (Q.p-1) := by
    simp [RightMoving,h.vp,h.lp,h.rp]
  have k : LeftMoving F S := ⟨t.u,t.l,t.r⟩
  refine ⟨_,_,plain i h.k k four (by norm_num),plain j h.k k four.neg (by norm_num),?_⟩
  apply Sky.ext <;> simp only [add,mul,square,product] <;> ring

theorem two_q (h : Travel F Q) (t : Fixed F S) :
    ∃ A B, Piece F A ∧ Piece F B ∧ add A B=⟨0,0,S,Q.n,Q.q⟩ := by
  have four : Fixed F 4 := by constructor <;> apply dn
  have i : LeftMoving F (Q.q+1) := by
    simp [LeftMoving,h.uq,h.lq,h.rq]
  have j : LeftMoving F (Q.q-1) := by
    simp [LeftMoving,h.uq,h.lq,h.rq]
  have k : RightMoving F S := ⟨t.v,t.l,t.r⟩
  refine ⟨_,_,plain k h.n i four (by norm_num),plain k h.n j four.neg (by norm_num),?_⟩
  apply Sky.ext <;> simp only [add,mul,square,product] <;> ring

theorem three_edge (h : Travel F Q) (g : Q.m=0 ∧ Q.k*Q.n=0) : Three F Q := by
  have z := Fixed.zero F
  rcases mul_eq_zero.mp g.2 with k|n
  · obtain ⟨A,B,u,v,e⟩ := two_q h z
    refine ⟨_,_,_,u,v,pure_p h z,?_⟩
    rw [e]
    apply Sky.ext <;> simp [add,k,g.1]
  obtain ⟨A,B,u,v,e⟩ := two_p h z
  refine ⟨_,_,_,u,v,pure_q h z,?_⟩
  rw [e]
  apply Sky.ext <;> simp [add,n,g.1]

theorem upper_three (h : Travel F Q) (j : Split Q) : Three F Q := by
  by_cases n : Q.m=0 ∧ Q.k*Q.n=0
  · exact three_edge h n
  exact three_split h j n

theorem upper_four (h : Travel F Q) : Four F Q := by
  obtain ⟨A,B,i,j,s⟩ := two_p h h.m
  obtain ⟨C,D,k,l,t⟩ := two_q h (Fixed.zero F)
  refine ⟨_,_,_,_,i,j,k,l,?_⟩
  rw [s,t]
  apply Sky.ext <;> simp [add]


end Cross.Duo
