module

public import PhysicsCAS.CrossQuadratic
public import PhysicsCAS.DuoWaves
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1200000
@[expose] public section
noncomputable section
namespace Cross

variable {K : Type*} [Field K] [CharZero K]

/-! Transport the free field equations, including the two weights,
along injections of differential fields. -/

variable {L : Type*} [Field L] [CharZero L] {F : Frame K} {G : Frame L} {i : K →+* L}

structure Extend (F : Frame K) (G : Frame L) (i : K →+* L) : Prop where
  u : ∀ x, G.u (i x)=i (F.u x)
  v : ∀ x, G.v (i x)=i (F.v x)
  l : ∀ x, G.l (i x)=i (F.l x)
  r : ∀ x, G.r (i x)=i (F.r x)

def Sky.over (Q : Sky K) (i : K →+* L) : Sky L :=
  ⟨i Q.p,i Q.k,i Q.m,i Q.n,i Q.q⟩

def Ray.over (A : Ray K) (i : K →+* L) : Ray L := ⟨i A.a,i A.b,i A.c⟩

namespace Extend

variable {Q : Sky K} {A B : Ray K} {p x y : K}

theorem fixed (h : Extend F G i) (s : Fixed F p) : Fixed G (i p) := by
  constructor <;> simp only [h.u,h.v,h.l,h.r,s.u,s.v,s.l,s.r,map_zero]

theorem travel (h : Extend F G i) (q : Travel F Q) : Travel G (Q.over i) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,h.fixed q.k,h.fixed q.m,h.fixed q.n⟩
  all_goals simp only [Sky.over,h.u,h.v,h.l,h.r,q.vp,q.uq,q.lp,q.lq,q.rp,q.rq,map_zero]
  · exact (map_ne_zero i).mpr q.moves
  exact (map_ne_zero i).mpr q.other

theorem maxwell (h : Extend F G i) (s : Maxwell F A) : Maxwell G (A.over i) := by
  constructor <;> simp only [Ray.over,h.u,h.v,h.l,h.r,s.first,s.second,s.third,s.fourth]

theorem wave (h : Extend F G i) (s : Wave F p) : Wave G (i p) := by
  rw [Wave,h.v,h.u,h.r,h.l,s]

omit [CharZero K] [CharZero L] in
theorem blend (i : K →+* L) (s : Duo.Blend Q A B x y) :
    Duo.Blend (Q.over i) (A.over i) (B.over i) (i x) (i y) := by
  rw [←s]
  apply Sky.ext <;> simp only [Sky.over,Ray.over,add,mul,square,product,map_mul,map_add,map_ofNat]

end Extend

theorem Quad.extend (p : K) [Fact (¬ IsSquare p)] (F : Frame K) :
    Extend F (Quad.frame p F) (Quad.inc p) :=
  ⟨Quad.base p _,Quad.base p _,Quad.base p _,Quad.base p _⟩

end Cross
