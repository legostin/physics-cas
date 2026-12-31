module

public import PhysicsCAS.FluxMonotone

/-! The exponent is forced by the reduced equations if both signs of
the energy are admitted. The examples test necessity on the selected
stationarity equations only. D is free here. They do not assert existence
for a specified winding sum, full Hessian or flux lattice. -/
@[expose] public section
noncomputable section
namespace FluxSharp
open FluxBalance ScaleOrbit Dilation GaugeCeiling Real
set_option maxHeartbeats 2500000

theorem sufficient {z : Terms} (hp : z.Q=z.H+z.P)
    (hr : radialA z=z.C+7*z.energy)
    (hb : z.a*(z.l-z.a)/2=z.energy+2*(z.H+z.P+z.B+z.C)) : Stationary z := by
  have p : (fun i => z.orbit i 1 1) =
      cubic z.a z.l (z.H+z.P+z.B+z.C) (z.l^2*z.w^2/4+z.Q-z.D) := by
    funext i
    unfold Terms.orbit cubic
    ring
  have q : (fun j => z.orbit 1 j 1) =
      cubic z.a z.l (z.Q+z.B+z.C) (z.l^2*z.w^2/4+z.H+z.P-z.D) := by
    funext j
    unfold Terms.orbit cubic
    ring
  refine ⟨?_,?_,?_⟩
  · rw [p,(slope _ _ _ _).deriv,←p]
    unfold Terms.energy at hb
    linarith
  · rw [q,(slope _ _ _ _).deriv,←q]
    unfold Terms.energy at hb
    linarith
  · rw [(radialSlope z).deriv]
    linarith

def wallCost (r e : ℝ) := r/8+13*e/4-r^2/4
def chargeCost (r e : ℝ) := r/8-15*e/4

def witness (r e : ℝ) : State :=
  let H := wallCost r e
  let C := chargeCost r e
  ⟨1-r,1,0,H,1,0,2*√H,2*√C,0,0,0,H+2*C+6*e⟩

theorem data {r e : ℝ} (hh : 0 < wallCost r e) (hc : 0 < chargeCost r e) :
    (witness r e).terms = ⟨1-r,1,0,wallCost r e,0,wallCost r e,0,chargeCost r e,
      wallCost r e+2*chargeCost r e+6*e⟩ := by
  simp only [State.terms,witness,State.p,State.q,State.T,Terms.mk.injEq,
    mul_zero,add_zero,sub_zero,one_mul,zero_pow (by decide : 2≠0),
    mul_pow,sq_sqrt hh.le,sq_sqrt hc.le,true_and,and_true]
  norm_num

theorem exampleState {r e : ℝ} (hr : 0<r) (up : r<1/4)
    (lo : -r/100 ≤ e) (hi : e ≤ r/100) :
    Valid (witness r e) ∧ Balanced (witness r e) ∧
    0 < (witness r e).D ∧ (witness r e).E=e ∧
    (witness r e).drift=14*e-r^2/2 := by
  have hh : 0 < wallCost r e := by
    unfold wallCost
    linarith [mul_lt_mul_of_pos_left up hr]
  have hc : 0 < chargeCost r e := by unfold chargeCost; linarith
  have hd := data hh hc
  have he : (witness r e).terms.energy=e := by
    rw [hd]
    simp only [Terms.energy,Terms.orbit,wallCost,chargeCost]
    ring
  have hs : Stationary (witness r e).terms := by
    apply sufficient
    · rw [hd]
      simp
    · rw [he,hd]
      simp only [radialA,wallCost,chargeCost]
      ring
    · rw [he,hd]
      simp only [wallCost,chargeCost]
      ring
  have hb : Balanced (witness r e) :=
    ⟨hs,by simp [witness],by simp [witness],by simp [witness]⟩
  refine ⟨⟨by change 0 < 1-r; linarith,one_pos,hh,one_pos⟩,hb,?_,he,?_⟩
  · change 0 < wallCost r e+2*chargeCost r e+6*e
    unfold chargeCost
    linarith
  · have h := defect hb
    rw [State.E,he,hd] at h
    change 14*e-_ = ((1-r-1)^2+(1:ℝ)^2*0^2+1*0*0*(witness r e).T)/2+0 at h
    linarith

theorem unique (k : ℝ)
    (h : ∀ s : State, Valid s → Balanced s → 0 < s.D → s.drift ≤ k*s.E) :
    k=14 := by
  by_contra ne
  rcases lt_or_gt_of_ne ne with lt|gt
  · obtain ⟨r,hr,hi⟩ := exists_between (show (0:ℝ)<min (1/4) ((14-k)/50) by
      exact lt_min (by norm_num) (by linarith))
    obtain ⟨hu,hv⟩ := lt_min_iff.mp hi
    obtain ⟨v,b,d,e,l⟩ := exampleState hr hu (show -r/100≤r/100 by linarith) le_rfl
    have p := h _ v b d
    rw [e,l] at p
    linarith [mul_lt_mul_of_pos_left hv hr]
  · obtain ⟨r,hr,hi⟩ := exists_between (show (0:ℝ)<min (1/4) ((k-14)/50) by
      exact lt_min (by norm_num) (by linarith))
    obtain ⟨hu,hv⟩ := lt_min_iff.mp hi
    obtain ⟨v,b,d,e,l⟩ := exampleState hr hu le_rfl (show -r/100≤r/100 by linarith)
    have p := h _ v b d
    rw [e,l] at p
    linarith [mul_lt_mul_of_pos_left hv hr]

end FluxSharp
