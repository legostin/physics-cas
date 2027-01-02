module

public import SightStep
import all OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.VacuumWaveFocusing
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic.Shoots
import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Coordinates
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.ManCurvatureAssembly

/-! Instantiate the screen estimate with the optical beams of the packed atlas.
The proof uses the strong (packed) form of the same optical theorem, and
formulates its conclusion entirely in the public vocabulary of the task. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section

namespace PhysicsCAS.December
open Set Filter MeasureTheory
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
open OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam
open OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic
open OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Observation

open OAI.MathematicalPhysics.VacuumCollapse.LightFocusing
attribute [local instance] Observation.coverOfPack
variable {Y : Mfd 3} [Pack Y] {g : MetricField Y} {z : StateOn Y} {u : Pencil Y}


private theorem rayFacts (hg : Beam.OnStage g) (sweep : Observation.Sweeps g)
    (h : Observation.Shoots g z u) :
    goodClock z u ∧ ContinuousOn (tide g ∘ u.r) band ∧
      (tide g z).trace=focusing g z := by
  let : CurvatureAPI := makeCurvatureAPI
  have r := (Observation.shoots_iff.mp h).ray
  have valid : IsFrame (g z.event) z.F := by
    have p := r.valid _ h.level_mem
    rw [h.start] at p
    exact p
  refine ⟨⟨convex_Icc _ _,h.level_mem,h.affine_zero,h.clock,
    fun t ht => r.tick_ne hg ht,?_⟩,r.tide_cont hg,Optic.focus hg h.level_mem valid⟩
  intro t ht ne zero
  have eq := zero.trans h.affine_zero.symm
  rcases sweep.affine h with a|a
  · exact ne (a.injOn ht h.level_mem eq)
  exact ne (a.injOn ht h.level_mem eq)

private theorem empty (hg : Beam.Vacuum g) (sweep : Observation.Sweeps g)
    (h : Observation.Shoots g z u) :
    Tendsto (fun t => (observe u t).trace) (origin z) (𝓝 0) ∧
      Tendsto (areaReading u) (origin z) (𝓝 0) := by
  obtain ⟨a,b,c⟩ := rayFacts hg.toOnStage sweep h
  have w := traceLimit (localRead h a b)
  have q := hg.zero ((Optic.preferred_inside z).box h.level_mem)
  rw [Optic.see_pref, Beam.formula, Optic.preferred, preferred_panel] at q
  have eq : (Stage Y).ricci g z.event=0 := q
  have y := areaHere h a b
  rw [c, focusing,eq,bil,Matrix.zero_mulVec,dotProduct_zero] at w y
  exact ⟨w,y⟩

private theorem physical {h : ℕ → ℝ} {a : ℕ → MetricField Y} {D : Set Y}
    (r : Beam.Realization g D h a) : Observation.Realization g D h a := by
  refine ⟨r.pos,r.to_zero,fun n => ?_,r.initial,r.uniform,r.weak,r.wavelength,
    fun k => (r.optics k).mono fun _ y => Observation.agrees y⟩
  have p := r.vacuum n
  exact ⟨⟨p.cd,p.symm,p.sliced⟩,p.zero⟩

private theorem sameOrigin (i : Patch Y) (x : X) (F : Mat 4 4)
    (a : MetricField Y) : origin (Observation.launch a i x F) =
        origin (Observation.launch g i x F) := by
  apply congrArg (fun s => 𝓝[band \ {s}] s)
  apply congrArg (fun z : ℝ × Y => z.1)
  unfold Observation.launch Observation.here
  rfl

private theorem extract {h : ℕ → ℝ} {a : ℕ → MetricField Y} {D : Set Y}
    (hg : Beam.OnStage g) (r : Beam.Realization g D h a) :
    ∃ m, Tendsto m atTop atTop ∧ Recover g a m := by
  have o := physical r
  obtain ⟨m,grow,_,p⟩ := GrowingTests.select (fun j => o.optics (accuracy j))
    (tendsto_id : Tendsto (fun n : ℕ => n) atTop atTop)
  have selected : ∀ᶠ n in atTop, Observation.Agrees g (a n) (h n) (accuracy (m n)) :=
    p.mono fun n hn => hn (m n) le_rfl
  have sweep := selected.exists.choose_spec.background
  refine ⟨m,grow,?_⟩
  intro i x F hx hF
  obtain ⟨u₀,hu₀⟩ := sweep.launchable (i:=i) hx hF
  refine ⟨⟨u₀,hu₀⟩,?_,?_⟩
  · have pick (n) : ∃ v, Observation.Sweeps (a n) →
        Observation.Shoots (a n) (Observation.launch (a n) i x F) v := by
      by_cases yes : Observation.Sweeps (a n)
      · obtain ⟨v,q⟩ := yes.launchable (i:=i) hx hF
        exact ⟨v,fun _ => q⟩
      exact ⟨u₀,fun f => (yes f).elim⟩
    choose v hv using pick
    exact ⟨v,selected.mono fun n hn => hv n hn.actual⟩
  intro u v shoot act
  obtain ⟨clock,cont,foc⟩ := rayFacts hg sweep shoot
  apply simultaneous (h:=h) shoot clock cont foc _ _ grow
  · filter_upwards [selected,act] with n hn vn
    have now := empty (z:=Observation.launch (a n) i x F) (r.vacuum n) hn.actual vn
    rw [sameOrigin (g:=g)] at now
    exact now
  have rates : Tendsto (fun n => (accuracy (m n) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (accuracy_limit.comp grow)
  filter_upwards [selected,act,tendsto_atTop.mp rates ‖F‖] with n hn vn large
  exact hn.compare i x F hx hF large u (v n) shoot vn

/-- A single screen scale for all fixed frame launches. The two iterated
limits of its trace are 0 and the background Ricci contraction. -/
public theorem opticalRecovery : OpticalRecovery := by
  intro M _ reg oriented
  obtain ⟨c,unchanged,pack,run⟩ := focusing_by_vacuum_waves M reg oriented
  refine ⟨c,unchanged,Observation.coverOfPack c.on,?_⟩
  intro g f gas D openD fuelD
  have w : Beam.Gas g f :=
    ⟨gas.cd,gas.sliced,gas.cd_f,gas.band,gas.nonneg,gas.carries,gas.einstein⟩
  obtain ⟨h,a,r⟩ := run w openD fuelD
  obtain ⟨m,grow,read⟩ := extract w.onStage r
  exact ⟨h,a,m,physical r,grow,read⟩

end PhysicsCAS.December
