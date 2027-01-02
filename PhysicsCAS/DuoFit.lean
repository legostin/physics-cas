module

public import PhysicsCAS.DuoWaves
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace Cross.Duo

variable {K : Type*} [Field K] [CharZero K]

/-! Construct explicit representations with no square roots.
One denominator always satisfies the wave equation. The other
will be allowed to be free, or constrained, in separate tests. -/

def first (Q : Sky K) := Q.p+Q.q-Q.m
def det (Q : Sky K) := Q.p*Q.q-(Q.m/2)^2
def second (Q : Sky K) := first Q/det Q
def beam (Q : Sky K) : Ray K := ⟨Q.p-Q.m/2,0,Q.m/2-Q.q⟩
def both (K : Type*) [Field K] : Ray K := ⟨1,0,1⟩

variable {F : Frame K} {A B : Ray K} {Q : Sky K} {x y S T : K}

theorem first_ne (h : Travel F Q) : first Q≠0 := by
  apply nonzero (D:=F.u)
  rw [first,map_sub,map_add,h.uq,h.m.u,add_zero,sub_zero]
  exact h.moves

theorem det_ne (h : Travel F Q) : det Q≠0 := by
  apply nonzero (D:=F.u)
  rw [det,map_sub,dprod,h.uq,dsq,ddiv _ h.m.u (dn _ 2),mul_zero,mul_zero,add_zero,sub_zero]
  exact mul_ne_zero h.moves h.q

theorem second_ne (h : Travel F Q) : second Q≠0 := div_ne_zero (first_ne h) (det_ne h)

theorem beam_plane (h : Travel F Q) : Plane F (beam Q) := by
  have i := h.m.div (Fixed.two F)
  exact ⟨⟨by rw [beam,map_sub,h.vp,i.v,sub_zero],
    by rw [beam,map_sub,h.lp,i.l,sub_zero],
    by rw [beam,map_sub,h.rp,i.r,sub_zero]⟩,Fixed.zero F,
    by rw [beam,map_sub,i.u,h.uq,sub_zero],by rw [beam,map_sub,i.l,h.lq,sub_zero],
    by rw [beam,map_sub,i.r,h.rq,sub_zero]⟩

theorem both_plane (F : Frame K) : Plane F (both K) := by
  have i := Fixed.one F
  exact ⟨⟨i.v,i.l,i.r⟩,Fixed.zero F,i.u,i.l,i.r⟩

theorem first_wave (h : Travel F Q) : Wave F (first Q) := by
  simp only [Wave,first,map_add,map_sub,h.vp,h.m.v,h.m.r,h.rq,h.rp,map_zero,
    F.uv Q.q,h.uq,add_zero,zero_add,sub_zero]

theorem second_wave (h : Travel F Q) (m : Q.m=0) : Wave F (second Q) := by
  have p := h.p
  have q := h.q
  have r : second Q=Q.p⁻¹+Q.q⁻¹ := by
    rw [second,first,det,m]
    field_simp
    ring
  rw [Wave,r,map_add F.v,map_add F.r,zero_inverse _ h.vp,zero_inverse _ h.rp,
    zero_inverse _ h.rq,zero_add,zero_add,F.uv,zero_inverse _ h.uq,map_zero,map_zero]

theorem fit (h : Travel F Q) (i : Q.k=0) (j : Q.n=0) :
    Blend Q (beam Q) (both K) (first Q)⁻¹ (second Q)⁻¹ := by
  have n := first_ne h
  have t : (second Q)⁻¹=det Q/first Q := inv_div _ _
  rw [t]
  apply Sky.ext
  all_goals simp only [beam,both,add,mul,square,product,i,j]
  all_goals field_simp
  all_goals unfold first det
  all_goals ring

end Cross.Duo
