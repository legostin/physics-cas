module

public import PhysicsCAS.DuoThree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace Cross.Duo

variable {K : Type*} [Field K] [CharZero K]

/-! Only one unrestricted denominator is needed to avoid
all field extensions in an upper bound of three. -/

def Flexible (F : Frame K) (Q : Sky K) :=
  ∃ A B C S T, Plane F A ∧ Plane F B ∧ Plane F C ∧ S≠0 ∧ T≠0 ∧ Wave F S ∧
    add (add (mul S⁻¹ (square A)) (mul T⁻¹ (square B))) (square C)=Q

variable {F : Frame K} {A B : Ray K} {Q : Sky K} {x y S T : K}

theorem upper_flexible (h : Travel F Q) : Flexible F Q := by
  let a := Q.k/2
  let c := Q.n/2
  let U : Sky K := ⟨Q.p-a^2,0,Q.m-(2*a*c+4),0,Q.q-c^2⟩
  have i : Fixed F a := h.k.div (Fixed.two F)
  have j : Fixed F c := h.n.div (Fixed.two F)
  have four : Fixed F 4 := by constructor <;> apply dn
  have v : Travel F U := by
    have x := i.sq
    have y := j.sq
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,Fixed.zero F,
      h.m.sub ((((Fixed.two F).mul i).mul j).add four),Fixed.zero F⟩
    all_goals simp only [U,map_sub,x.u,x.v,x.l,x.r,y.u,y.v,y.l,y.r,
      h.vp,h.uq,h.lp,h.lq,h.rp,h.rq,sub_zero,h.moves,h.other,ne_eq,not_false_eq_true]
  refine ⟨_,_,⟨a,1,c⟩,_,_,beam_plane v,both_plane F,
    ⟨⟨i.v,i.l,i.r⟩,Fixed.one F,j.u,j.l,j.r⟩,first_ne v,second_ne v,first_wave v,?_⟩
  have g := fit v rfl rfl
  unfold Blend at g
  rw [g]
  apply Sky.ext <;> simp only [U,add,product,square,a,c] <;> ring

/-- The three lower tests on a common target, with constructive
upper bounds. A piece has a simple scalar and a planar Maxwell field. -/
theorem counts (F : Frame K) (Q : Sky K) (h : Travel F Q) :
    (∀ A S, Maxwell F A → ¬ Match Q A A S) ∧
    (Allowed F Q AnyScalar AnyScalar ↔ Even Q) ∧
    (Allowed F Q (Wave F) AnyScalar ↔ Even Q) ∧
    (Allowed F Q (Wave F) (Wave F) ↔ Pure Q) ∧
    (TwoBounded F Q ↔ Pure Q) ∧
    (∀ A S, Plane F A → Simple F S → Maxwell F A ∧ Wave F S ∧ Bounded F.u F.v S) ∧
    Flexible F Q ∧ (Split Q → Three F Q) ∧ Four F Q := by
  obtain ⟨w,v,u,_⟩ := classification F Q h
  exact ⟨fun _ _ f => no_single h f,u,v,w,(rank_classification F Q h).1,
    fun _ _ f j => ⟨f.maxwell,j.good⟩,upper_flexible h,upper_three h,upper_four h⟩

end Cross.Duo
