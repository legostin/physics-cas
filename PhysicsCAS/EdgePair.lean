module

public import PhysicsCAS.BeamGate

/-! Paired polynomial bounds for the two halves of a smooth transition. -/
@[expose] public section
noncomputable section
namespace Beam
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 2300000

open Pulse
namespace Edge

theorem reflect (x : ℝ) : plateau (1-x)=plateau x := by
  rw [plateau,plateau,sub_sub_cancel,mul_comm]

theorem complement (x : ℝ) : smoothTransition x+smoothTransition (1-x)=1 := by
  have a := smoothTransition.pos_denom x
  simp only [smoothTransition, sub_sub_cancel]
  rw [add_comm (expNegInvGlue (1-x)) (expNegInvGlue x),←add_div,div_self a.ne']

theorem rampStart {x : ℝ} (a : x ≤ 1/4) : plateau x=smoothTransition (4*x) := by
  rw [plateau,smoothTransition.one_of_one_le (by linarith : 1≤4*(1-x)),mul_one]

theorem fold {x : ℝ} (a : x ∈ Icc (0:ℝ) (1/4)) :
    plateau (1/4-x)=1-plateau x := by
  rw [rampStart (by linarith [a.1]),rampStart a.2,show (4:ℝ)*(1/4-x)=1-4*x by ring]
  linarith [complement (4*x)]

theorem leftHalf {x : ℝ} (a : x ∈ Icc (0:ℝ) (1/8)) : plateau x≤1/2 := by
  rw [rampStart (by linarith [a.2])]
  linarith [smoothTransition.monotone (by linarith [a.2] : 4*x≤1-4*x),complement (4*x)]

def floorPoly (x : ℝ) := 1/20+13*x/80
def ceilPoly (x : ℝ) := (1/4+x)^2+(1-8*x)/64
def pair (x y : ℝ) := (x-1/2)^2*y^2+(1/4+x)^2*(1-y)^2

/-- The minimum over all y is AB/(A+B). A chord suffices on the small interval. -/
theorem below {x : ℝ} (a : x ∈ Icc (0:ℝ) (1/8)) (y : ℝ) : floorPoly x≤pair x y := by
  let A := (x-1/2)^2
  let B := (1/4+x)^2
  have s : 0<A+B := by unfold A B; have := a.1; positivity
  have p : 0≤47+112*x-160*x^2 := by nlinarith [a.1,a.2]
  have r : 0≤x*(1-8*x)*(47+112*x-160*x^2)/1280 :=
    div_nonneg (mul_nonneg (mul_nonneg a.1 (by linarith [a.2])) p) (by norm_num)
  have k : A*B-(A+B)*floorPoly x=x*(1-8*x)*(47+112*x-160*x^2)/1280 := by
    unfold A B floorPoly; ring
  have t : (A+B)*pair x y-A*B=((A+B)*y-B)^2 := by unfold A B pair; ring
  apply le_of_mul_le_mul_left _ s
  linarith only [r,k,t,sq_nonneg ((A+B)*y-B)]

/-- Convexity on 0 ≤ y ≤ 1/2 reduces the upper estimate to the two endpoints. -/
theorem above {x y : ℝ} (a : x ∈ Icc (0:ℝ) (1/8)) (b : y ∈ Icc (0:ℝ) (1/2)) :
    pair x y≤ceilPoly x := by
  have p := mul_nonneg (show 0≤1-2*y by linarith [b.2]) (show 0≤1-8*x by linarith [a.2])
  have q := mul_nonneg (mul_nonneg b.1 a.1) (show 0≤x+1 by linarith [a.1])
  have r := mul_nonneg (mul_nonneg b.1 (show 0≤1/2-y by linarith [b.2]))
    (add_nonneg (sq_nonneg (x-1/2)) (sq_nonneg (1/4+x)))
  unfold pair ceilPoly
  linarith only [p,q,r]

theorem estimate {x : ℝ} (a : x ∈ Icc (0:ℝ) (1/8)) :
    tilt x^2+tilt (1/4-x)^2 ∈ Icc (floorPoly x) (ceilPoly x) := by
  rw [show tilt x^2+tilt (1/4-x)^2=pair x (plateau x) by
    rw [tilt,tilt,fold (show x ∈ Icc (0:ℝ) (1/4) from ⟨a.1,by linarith [a.2]⟩)]
    unfold pair; ring]
  exact ⟨below a _,above a ⟨(plateauUnit x).1,leftHalf a⟩⟩

end Edge
end Beam
