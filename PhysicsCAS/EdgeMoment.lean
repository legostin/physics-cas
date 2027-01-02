module

public import PhysicsCAS.EdgePair

/-! Exact mass and a rigorous interval for the centered second moment of the squared pulse. -/
@[expose] public section
noncomputable section
namespace Beam
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 2300000

open Pulse
namespace Edge

variable {f : ℝ → ℝ}

theorem half (h : Continuous f) :
    prim f (1/4) = prim (fun x => f x + f (1/4-x)) (1/8) := by
  have c : Continuous (fun x => f (1/4-x)) := by fun_prop
  rw [primAdd h (1/8)]
  unfold prim
  rw [intervalIntegral.integral_add (h.intervalIntegrable _ _)
    (c.intervalIntegrable _ _),intervalIntegral.integral_comp_sub_left f (1/4),sub_zero,
    show (1:ℝ)/4-1/8=1/8 by norm_num]

theorem split (h : Continuous f) (r : ∀ x, f (1-x)=f x) :
    prim f 1 = 2 * prim f (1/4) + ∫ x in (1/4:ℝ)..3/4, f x := by
  have j := intervalIntegral.integral_comp_sub_left (a:=0) (b:=1/4) f 1
  simp only [r,sub_zero,show (1:ℝ)-1/4=3/4 by norm_num] at j
  rw [primAdd h (3/4) 1,primAdd h (1/4) (3/4),←j]
  unfold prim; ring

theorem trueMass : mass=3/4 := by
  have h := smoothPulse.smooth.continuous
  have a : prim (fun t => plateau t+plateau (1/4-t)) (1/8) =
      ∫ _ in (0:ℝ)..1/8, (1:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num : (0:ℝ)≤1/8)]
    intro t ht
    dsimp only
    rw [fold (show t ∈ Icc (0:ℝ) (1/4) from ⟨ht.1,by linarith [ht.2]⟩)]
    ring
  have b : (∫ t in (1/4:ℝ)..3/4, plateau t) = ∫ _ in (1/4:ℝ)..3/4, (1:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num : (1:ℝ)/4≤3/4)]
    exact smoothPulse.top
  rw [mass,split h reflect,half h,a,b]
  norm_num [smul_eq_mul]

theorem evalLower : prim floorPoly (1/8)=77/10240 := by
  have jet (x : ℝ) : HasDerivAt (fun x => x/20+13*x^2/160) (floorPoly x) x := by
    have i := hasDerivAt_id' x
    convert (i.div_const 20).add (((i.pow 2).const_mul 13).div_const 160) using 1
    unfold floorPoly; ring
  rw [evalPrim (by unfold floorPoly; fun_prop) jet]
  norm_num

theorem evalUpper : prim ceilPoly (1/8)=41/3072 := by
  have jet (x : ℝ) : HasDerivAt (fun x => (1/4+x)^3/3+(x-4*x^2)/64) (ceilPoly x) x := by
    have i := hasDerivAt_id' x
    convert (((i.const_add (1/4)).pow 3).div_const 3).add
      ((i.sub ((i.pow 2).const_mul 4)).div_const 64) using 1
    unfold ceilPoly; ring
  rw [evalPrim (by unfold ceilPoly; fun_prop) jet]
  norm_num

theorem center : (∫ t in (1/4:ℝ)..3/4, tilt t^2)=1/96 := by
  have a : (∫ t in (1/4:ℝ)..3/4, tilt t^2)=∫ t in (1/4:ℝ)..3/4, (t-1/2)^2 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (by norm_num : (1:ℝ)/4≤3/4)]
    intro t ht
    dsimp only
    rw [tilt,smoothPulse.top _ ht,mul_one]
  have jet (t : ℝ) : HasDerivAt (fun x => (x-1/2)^3/3) ((t-1/2)^2) t := by
    convert ((((hasDerivAt_id' t).sub_const (1/2)).pow 3).div_const 3) using 1
    ring
  rw [a,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => jet t)
      ((show Continuous (fun t : ℝ => (t-1/2)^2) by fun_prop).intervalIntegrable _ _)]
  norm_num

theorem moment : prim (fun t => tilt t^2) 1 ∈ Icc (391/15360:ℝ) (19/512) := by
  have h := tiltSmooth.continuous
  have r (x : ℝ) : tilt (1-x)^2=tilt x^2 := by rw [tilt,tilt,reflect]; ring
  have c : Continuous (fun x => tilt x^2+tilt (1/4-x)^2) := by fun_prop
  have a : prim floorPoly (1/8)≤prim (fun x => tilt x^2+tilt (1/4-x)^2) (1/8) :=
    intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1/8)
      ((show Continuous floorPoly by unfold floorPoly; fun_prop).intervalIntegrable _ _)
      (c.intervalIntegrable _ _) (fun _ hx => (estimate hx).1)
  have b : prim (fun x => tilt x^2+tilt (1/4-x)^2) (1/8)≤prim ceilPoly (1/8) :=
    intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1/8)
      (c.intervalIntegrable _ _)
      ((show Continuous ceilPoly by unfold ceilPoly; fun_prop).intervalIntegrable _ _)
      (fun _ hx => (estimate hx).2)
  have t : Continuous (fun x => tilt x ^ 2) := by fun_prop
  rw [split t r,center,half t]
  rw [evalLower] at a
  rw [evalUpper] at b
  constructor <;> linarith

end Edge
end Beam
