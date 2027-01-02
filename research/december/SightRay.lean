module

public import SightSpec

/-! Analytic reading of one pencil at the vertex and at displaced screens. -/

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


def entry (i j : Fin 2) : Screen →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ({ toFun := fun A : Screen => A i j
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Screen →ₗ[ℝ] ℝ)
    1 (fun A => by rw [one_mul]; exact Matrix.norm_entry_le_entrywise_sup_norm A)

theorem traceLimit {ι : Type*} {l : Filter ι} {A : ι → Screen} {T : Screen}
    (h : Tendsto A l (𝓝 T)) :
    Tendsto (fun n => (A n).trace) l (𝓝 T.trace) :=
  (continuous_id.matrix_trace (n:=Fin 2) (R:=ℝ)).continuousAt.tendsto.comp h

variable [Cover Y] {g : MetricField Y} {z : StateOn Y} {u : Pencil Y}

abbrev origin (z : StateOn Y) := 𝓝[band \ {level z}] (level z)

def goodClock (z : StateOn Y) (u : Pencil Y) :=
  Vertex.Clock band (level z) u.affine (tick ∘ u.r)

def impact (g : MetricField Y) (u : Pencil Y) (i j : Fin 2) (t : ℝ) :=
  (tide g (u.r t)*u.D t) i j

theorem component (h : Observation.Shoots g z u) (i j : Fin 2) :
    Vertex.Ray band (level z) ((1 : Screen) i j) (tick ∘ u.r)
      (fun t => u.D t i j) (fun t => u.P t i j) (impact g u i j) := by
  refine ⟨by simp [h.D_zero],by rw [h.P_one],?_,?_⟩
  · intro t ht
    exact (entry i j).hasFDerivAt.comp_hasDerivWithinAt t (h.jacobi.dx t ht)
  intro t ht
  exact (entry i j).hasFDerivAt.comp_hasDerivWithinAt t (h.jacobi.dp t ht)

theorem response (h : Observation.Shoots g z u) (clock : goodClock z u)
    (cont : ContinuousOn (tide g ∘ u.r) band) (i j : Fin 2) :
    Tendsto (fun t => impact g u i j t/u.affine t) (origin z)
      (𝓝 (tide g z i j)) := by
  have lim : Tendsto (tide g ∘ u.r) (origin z) (𝓝 (tide g z)) := by
    have w := ((cont _ h.level_mem).mono
      (show band \ {level z} ⊆ band from sdiff_subset)).tendsto
    simpa only [Function.comp_apply, h.start] using w
  have sum := tendsto_finsetSum (a:=fun k : Fin 2 => tide g z i k * (1 : Screen) k j)
    (f:=fun k t => tide g (u.r t) i k * (u.D t k j / u.affine t))
    Finset.univ (fun k _ => ((tendsto_matrix.mp lim) i k).mul
      (Vertex.first clock (component h k j)))
  have id : (∑ k : Fin 2, tide g z i k * (1 : Screen) k j)=tide g z i j := by
    rw [←Matrix.mul_apply, Matrix.mul_one]
  rw [id] at sum
  apply sum.congr
  intro t
  simp only [impact,Matrix.mul_apply,Finset.sum_div, mul_div_assoc]

theorem localRead (h : Observation.Shoots g z u) (clock : goodClock z u)
    (cont : ContinuousOn (tide g ∘ u.r) band) :
    Tendsto (observe u) (origin z) (𝓝 (tide g z)) := by
  rw [tendsto_matrix]
  intro i j
  exact Vertex.cubic clock (component h i j) (response h clock cont i j)

theorem movingRead {v : ℕ → Pencil Y} {t : ℕ → ℝ}
    (h : Observation.Shoots g z u) (clock : goodClock z u)
    (cont : ContinuousOn (tide g ∘ u.r) band)
    (time : Tendsto t atTop (origin z))
    (rate : ∀ᶠ n in atTop, |(v n).affine (t n)-u.affine (t n)| ≤ |t n-level z|^4)
    (image : ∀ᶠ n in atTop, ‖(v n).D (t n)-u.D (t n)‖ ≤ |t n-level z|^4) :
    Tendsto (fun n => observe (v n) (t n)) atTop (𝓝 (tide g z)) := by
  rw [tendsto_matrix]
  intro i j
  apply Vertex.recover (B:=fun n => (v n).affine (t n)) (Y:=fun n => (v n).D (t n) i j)
    clock (component h i j) (response h clock cont i j) time rate
  filter_upwards [image] with n hn
  rw [←Real.norm_eq_abs]
  exact (Matrix.norm_entry_le_entrywise_sup_norm (i:=i) (j:=j) _).trans hn

end PhysicsCAS.December
