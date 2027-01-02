module

public import SightRay

/-! Scalar readout. No orientation or screen basis information is required. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
@[expose] public section
noncomputable section

namespace PhysicsCAS.December
open Set Filter MeasureTheory
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
open OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam
open OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic
open OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Observation

variable {Y : Mfd 3}


theorem areaIdentity (v : Pencil Y) (t : ℝ) :
    6*((v.affine t)^2 - (v.D t).det)/(v.affine t)^4 =
    (observe v t).trace - (v.affine t)^2*(observe v t).det/6 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two,
    Matrix.det_fin_two,observe,Matrix.of_apply,Vertex.read]
  simp only [Matrix.one_apply,Fin.zero_ne_one,show (1:Fin 2)≠0 by decide,↓reduceIte]
  by_cases e : v.affine t=0
  · simp [e]
  field_simp
  ring

variable {ι : Type*} {l : Filter ι} {v : ι → Pencil Y} {t : ι → ℝ} {T : Screen}

theorem areaSmall
    (clock : Tendsto (fun n => (v n).affine (t n)) l (𝓝 0))
    (screen : Tendsto (fun n => observe (v n) (t n)) l (𝓝 T)) :
    Tendsto (fun n => areaReading (v n) (t n)) l (𝓝 T.trace) := by
  let q (i) := (v i).affine (t i)
  let D (i) := ((v i).D (t i)).det
  let sign (i) := 6*(q i^2-D i)/q i^4
  have det : Tendsto (fun n => (observe (v n) (t n)).det) l (𝓝 T.det) :=
    (continuous_id.matrix_det (R:=ℝ) (n:=Fin 2)).continuousAt.tendsto.comp screen
  have yes : Tendsto sign l (𝓝 T.trace) := by
    have z := (traceLimit screen).sub (((clock.pow 2).mul det).div_const 6)
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,zero_div,sub_zero] at z
    exact z.congr fun n => (areaIdentity (v n) (t n)).symm
  have small : Tendsto (fun i => sign i*q i^2) l (𝓝 0) := by
    simpa using yes.mul (clock.pow 2)
  apply yes.congr'
  filter_upwards [small.eventually_lt_const (by norm_num : (0:ℝ)<6)] with i hi
  change 6*(q i^2-D i)/q i^4=6*(q i^2-|D i|)/q i^4
  by_cases e : q i=0
  · simp [e]
  have pos : 0≤D i := by
    unfold sign at hi
    field_simp at hi
    rw [div_lt_iff₀ (sq_pos_of_ne_zero e)] at hi
    linarith only [hi]
  rw [abs_of_nonneg pos]

theorem areaHere [Cover Y] {g : MetricField Y} {z : StateOn Y} {u : Pencil Y}
    (h : Observation.Shoots g z u) (clock : goodClock z u)
    (cont : ContinuousOn (tide g ∘ u.r) band) :
    Tendsto (areaReading u) (origin z) (𝓝 (tide g z).trace) := by
  have a : Tendsto u.affine (origin z) (𝓝 0) := by
    rw [←h.affine_zero]
    exact ((h.clock _ h.level_mem).continuousWithinAt.mono sdiff_subset).tendsto
  exact areaSmall (v:=fun _ => u) (t:=id) a (localRead h clock cont)

end PhysicsCAS.December
