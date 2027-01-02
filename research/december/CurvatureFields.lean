module

public import CurvatureSampling
public import PhysicsCAS.CopySignal

/-! Conditional tests for proposed gravitational and electromagnetic
decompositions. Neither existence of a single copy nor its field equations
are hypotheses of the upstream collapse theorem. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace PhysicsCAS.December

open OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
open OAI.MathematicalPhysics.VacuumCollapse.CosmicCensorship
open Set Filter CurvatureProbe
open scoped Topology ContDiff

variable {N : Mfd 4}

def Probed (g : Lor N) (M : Set N) (massive : Bool) :=
  ∃ a < (0:ℝ), ∃ γ : ℝ → Tangent N,
    g.GeoOn γ (Ioo a 0) ∧
    (∀ t ∈ Ioo a 0, (γ t).base ∈ M ∧ g.IsCausal (γ t) ∧ (γ t).vec ≠ 0 ∧
      g.normSq (γ t) = if massive then -1 else 0) ∧
    (∀ K : ℝ, ∃ᶠ t in 𝓝[<] (0:ℝ), K < t ^ 2 * |g.kretsch (γ t).base|) ∧
    ∃ e : OpenPartialHomeomorph N (V 4),
      CdOn N (flat 4) 3 e e.source ∧ CdOn (flat 4) N 3 e.symm e.target ∧
      MapsTo (fun t => (γ t).base) (Ioo a 0) e.source ∧
      Plans (fun t => pair g e (γ t).base) a ∧
      CopyBound.Demands (fun t => pair g e (γ t).base) a

def CurvatureTests :=
  ∀ᶠ j : ℕ in atTop, ∃ u, WideOpen j u ∧ u.Nonempty ∧
    ∀ d ∈ u, HasDev (fun _ g M σ =>
      g.PastComplete M ∧ (∀ x ∈ M, g.Seen M x) ∧ FiniteArrival g M ∧
      (∀ massive, Probed g M massive) ∧ SmoothExtension g M σ) d

theorem probe {g : Lor N} {M : Set N} {m : Bool} (o : Sampled g M m) :
    Probed g M m := by
  obtain ⟨a,ha,γ,geo,causal,big,e,ce,cs,inside,plans⟩ := o
  refine ⟨a,ha,γ,geo,causal,big,e,ce,cs,inside,plans,CopyBound.demands ?_⟩
  intro v unit
  have r := ((plans a ha).1 v unit).1
  rwa [max_self] at r

theorem addTests (hyp : CurvatureSampling) : CurvatureTests := by
  filter_upwards [hyp] with j hj
  obtain ⟨u,hu,n,dev⟩ := hj
  refine ⟨u,hu,n,?_⟩
  intro d hd
  obtain ⟨V,g,M,σ,mg,data,past,seen,arrives,orbits,ext⟩ := dev d hd
  exact ⟨V,g,M,σ,mg,data,past,seen,arrives,fun m => probe (orbits m),ext⟩

theorem collapseTests : CurvatureTests := addTests universalSampling

end PhysicsCAS.December
