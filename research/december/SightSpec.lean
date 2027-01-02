module

public import Focus
public import PhysicsCAS.VertexStable

/-! What a single optical screen measures in the vacuum approximation.
The only beam data in the estimator are clock and Jacobi displacement. -/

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

/-- Signed affine length and the two by two screen response at one slice. -/
def observe (v : Pencil Y) (t : ℝ) : Screen :=
  Matrix.of fun i j => Vertex.read ((1 : Screen) i j) (v.affine t) (v.D t i j)

/-- The unsigned determinant is the area factor per unit initial screen angle. -/
def areaReading (v : Pencil Y) (t : ℝ) :=
  6*((v.affine t)^2-|(v.D t).det|)/(v.affine t)^4

def stride (k : ℕ) := 1/(k+2 : ℝ)

/-- Observe to the right in the first half of the slab, to the left in the second. -/
def screenTime (s : ℝ) (k : ℕ) := if s≤1/2 then s+stride k else s-stride k

def Sight (g : MetricField Y) (z : StateOn Y) (u : Pencil Y)
    (v : ℕ → Pencil Y) (m : ℕ → ℕ) : Prop :=
  let s := level z
  let near := 𝓝[band \ {s}] s
  let trial := fun n => observe (v n) (screenTime s (m n))
  (∀ t∈band, t≠s → Tendsto (fun n => observe (v n) t) atTop (𝓝 (observe u t)) ∧
    Tendsto (fun n => areaReading (v n) t) atTop (𝓝 (areaReading u t))) ∧
  Tendsto (observe u) near (𝓝 (tide g z)) ∧
  Tendsto (fun t => (observe u t).trace) near (𝓝 (focusing g z)) ∧
  Tendsto (areaReading u) near (𝓝 (focusing g z)) ∧
  (∀ᶠ n in atTop, Tendsto (fun t => (observe (v n) t).trace) near (𝓝 0) ∧
    Tendsto (areaReading (v n)) near (𝓝 0)) ∧
  Tendsto trial atTop (𝓝 (tide g z)) ∧
  Tendsto (fun n => (trial n).trace) atTop (𝓝 (focusing g z)) ∧
  Tendsto (fun n => areaReading (v n) (screenTime s (m n))) atTop (𝓝 (focusing g z))

variable [Cover Y]

def Recover (g : MetricField Y) (a : ℕ → MetricField Y) (m : ℕ → ℕ) : Prop :=
  ∀ (i : Patch Y) (x : X) (F : Mat 4 4), x∈Observation.core i → IsFrame (eta 4) F →
    let start := Observation.launch g i x F
    let background := Observation.Shoots g start
    let actual := fun v : ℕ → Pencil Y => ∀ᶠ n in atTop,
      Observation.Shoots (a n) (Observation.launch (a n) i x F) (v n)
    (∃ u, background u) ∧ (∃ v, actual v) ∧
      ∀ u v, background u → actual v → Sight g start u v m

def OpticalRecovery : Prop :=
  ∀ (M : Mfd 3) [CompactSpace M], Reg M ∞ → Atlas.Oriented M →
    ∃ c : Atlas.Change M, c.SameStructure ∧ ∃ _ : Cover c.on,
      ∀ {g : MetricField c.on} {f : Density c.on}, Observation.Gas g f →
        ∀ {D : Set c.on}, IsOpen D → fuel f ⊆ D →
          ∃ h a m, Observation.Realization g D h a ∧
            Tendsto m atTop atTop ∧ Recover g a m

end PhysicsCAS.December
