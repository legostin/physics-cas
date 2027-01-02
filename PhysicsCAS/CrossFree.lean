module

public import PhysicsCAS.CrossBase
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1200000
@[expose] public section
noncomputable section
namespace Cross

variable {K : Type*} [Field K] [CharZero K]

/-! The zero-rest-mass spin-two equations in a fixed dyad.
The five normalized components are p, k/2, m/6, n/2, q. -/

variable (F : Frame K) (Q : Sky K)

structure Planar : Prop where
  lp : F.l Q.p=0
  lk : F.l Q.k=0
  lm : F.l Q.m=0
  ln : F.l Q.n=0
  lq : F.l Q.q=0
  rp : F.r Q.p=0
  rk : F.r Q.k=0
  rm : F.r Q.m=0
  rn : F.r Q.n=0
  rq : F.r Q.q=0

structure Free : Prop where
  uk : 2*F.l Q.p=F.u Q.k
  um : 3*F.l Q.k=F.u Q.m
  un : F.l Q.m=3*F.u Q.n
  uq : F.l Q.n=2*F.u Q.q
  vn : 2*F.r Q.q=F.v Q.n
  vm : 3*F.r Q.n=F.v Q.m
  vk : F.r Q.m=3*F.v Q.k
  vp : F.r Q.k=2*F.v Q.p

theorem travel_iff : Travel F Q ↔ Planar F Q ∧ Free F Q ∧ F.u Q.p≠0 ∧ F.v Q.q≠0 := by
  constructor
  · intro h
    refine ⟨⟨h.lp,h.k.l,h.m.l,h.n.l,h.lq,h.rp,h.k.r,h.m.r,h.n.r,h.rq⟩,
      ?_,h.moves,h.other⟩
    constructor <;> simp only [h.lp,h.k.l,h.m.l,h.n.l,h.rq,h.k.r,h.m.r,h.n.r,
      h.k.u,h.k.v,h.m.u,h.m.v,h.n.u,h.n.v,h.uq,h.vp,mul_zero]
  rintro ⟨p,e,a,b⟩
  obtain ⟨uk,um,un,uq,vn,vm,vk,vp⟩ := e
  simp only [p.lp,p.lk,p.lm,p.ln,p.rq,p.rn,p.rm,p.rk,mul_zero] at uk um un uq vn vm vk vp
  exact ⟨a,b,by linear_combination -vp/2,by linear_combination -uq/2,p.lp,p.rp,p.lq,p.rq,
    ⟨uk.symm,by linear_combination -vk/3,p.lk,p.rk⟩,⟨um.symm,vm.symm,p.lm,p.rm⟩,
    ⟨by linear_combination -un/3,vn.symm,p.ln,p.rn⟩⟩

end Cross
