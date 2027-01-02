module

public import OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.VacuumWaveFocusing
public import PhysicsCAS.GrowingTests

/-! Physics CAS corollary of the OpenAI optical approximation theorem.
The diagonal is chosen *after* the sequence and its arbitrary diverging budget. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace PhysicsCAS.December
open Set Filter
open scoped ContDiff
open OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
open OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam
open OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Observation

theorem growingOptics (M : Mfd 3) [CompactSpace M] (r : Reg M ∞) (o : Atlas.Oriented M) :
    ∃ c : Atlas.Change M, c.SameStructure ∧ ∃ _ : Cover c.on,
      ∀ {g : MetricField c.on} {f : Density c.on}, Gas g f →
        ∀ {D : Set c.on}, IsOpen D → fuel f ⊆ D →
          ∃ h a, Realization g D h a ∧
            ∀ B : ℕ → ℕ, Tendsto B atTop atTop →
              ∃ R : ℕ → ℕ, Tendsto R atTop atTop ∧ (∀ n, R n≤B n) ∧
                ∀ᶠ n in atTop, ∀ k≤R n, Agrees g (a n) (h n) k := by
  obtain ⟨c,s,cover,run⟩ := vacuumWaveFocusing M r o
  refine ⟨c,s,cover,?_⟩
  intro g f hg D u v
  obtain ⟨h,a,w⟩ := run hg u v
  refine ⟨h,a,w,?_⟩
  intro B hb
  exact GrowingTests.select (P:=fun k n => Agrees g (a n) (h n) k) w.optics hb

end PhysicsCAS.December
