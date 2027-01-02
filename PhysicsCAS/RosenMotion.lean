module

public import PhysicsCAS.RosenMean

/-! Check the affine geodesic equation component by component in exactly
the connection used in the field equations. The clock of the transfer
integral converts optical derivatives into affine derivatives. -/
@[expose] public section
noncomputable section
namespace Rosen
open Real Axis
set_option maxHeartbeats 2400000

def tangent (p : Launch) (a w : ℝ) : Axis → ℝ
  | S => p.L/a^2
  | X => p.P*exp (-2*w)/a^2
  | Y => p.Q*exp (2*w)/a^2
  | V => (p.P*(p.P*exp (-2*w)/a^2)+p.Q*(p.Q*exp (2*w)/a^2)+p.mass^2)/(2*p.L)

def Parametrizes (r : Readout) (u : Axis → ℝ) : Prop :=
  r.clock*u S=1 ∧ r.x*u S=u X ∧ r.y*u S=u Y ∧ r.v*u S=u V

theorem convertStep {p : Launch} (hp : p.L≠0) {a : ℝ} (ha : 0<a) (w : ℝ) :
    Parametrizes (step p (a^2) w) (tangent p a w) ∧
    sum4 (fun i => sum4 (fun j => metric a w i j*tangent p a w i*tangent p a w j)) =
      -(p.mass^2) := by
  constructor
  · simp only [Parametrizes,step,tangent]
    refine ⟨?_,?_,?_,?_⟩ <;> field_simp
  · simp [sum4,metric,block,tangent,show -2*w= -(2*w) by ring,exp_neg]
    field_simp
    ring

def Geodesic (w d : ℝ → ℝ) (u : ℝ → Axis → ℝ) : Prop :=
  ∀ s i, DifferentiableAt ℝ (fun t => u t i) s ∧
    deriv (fun t => u t i) s*u s S +
      sum4 (fun j => sum4 (fun k => gamma w d s i j k*u s j*u s k))=0

theorem geodesic {w d e : ℝ → ℝ} (h : Solution w d e) {p : Launch} (hp : p.L≠0) :
    Geodesic w d (fun s => tangent p (radius s) (w s)) := by
  intro s i
  have ha := (lapse s).1
  have a := (lapse s).2.1.fun_pow 2
  have r : (radius s)^2 ≠ 0 := by positivity
  have z := (hasDerivAt_const s p.L).fun_div a r
  have x := (((h.slope s).const_mul (-2)).exp.const_mul p.P).fun_div a r
  have y := (((h.slope s).const_mul 2).exp.const_mul p.Q).fun_div a r
  have v := (((x.const_mul p.P).fun_add (y.const_mul p.Q)).add_const (p.mass^2)).div_const (2*p.L)
  cases i
  · refine ⟨z.differentiableAt,?_⟩
    simp [tangent,sum4,gamma,connection,z.deriv]
    field_simp
    ring
  · refine ⟨v.differentiableAt,?_⟩
    simp only [tangent]
    rw [v.deriv]
    simp [sum4,gamma,connection,show -2*w s= -(2*w s) by ring,exp_neg]
    field_simp
    ring
  · refine ⟨x.differentiableAt,?_⟩
    simp only [tangent]
    rw [x.deriv]
    simp [sum4,gamma,connection]
    field_simp
    ring
  · refine ⟨y.differentiableAt,?_⟩
    simp only [tangent]
    rw [y.deriv]
    simp [sum4,gamma,connection]
    field_simp
    ring

def Trajectory (w d : ℝ → ℝ) (p : Launch) : Prop :=
  Geodesic w d (fun s => tangent p (radius s) (w s)) ∧
  data area w p 0=⟨0,0,0,0⟩ ∧
  ∀ s, Tracks (data area w p) (step p (area s) (w s)) s ∧
    Parametrizes (step p (area s) (w s)) (tangent p (radius s) (w s)) ∧
    sum4 (fun i => sum4 (fun j => tensor w s i j*tangent p (radius s) (w s) i*
      tangent p (radius s) (w s) j))= -(p.mass^2)

theorem trajectory {w d e : ℝ → ℝ} (h : Solution w d e) {p : Launch} (hp : p.L≠0) :
    Trajectory w d p := by
  have a : Continuous radius := continuous_iff_continuousAt.mpr fun s =>
    (lapse s).2.1.continuousAt
  have u : Continuous w := continuous_iff_continuousAt.mpr fun s => (h.slope s).continuousAt
  exact ⟨geodesic h hp,initial _ _ _,fun s =>
    ⟨tracks (a.pow 2) u p s,convertStep hp (lapse s).1 (w s)⟩⟩

end Rosen
