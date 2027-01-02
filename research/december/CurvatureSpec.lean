module

public import Collapse
public import PhysicsCAS.ProbeSchedule
public import PhysicsCAS.ProbeBudget

/-! An independent question over the vocabulary of the CosmicCensorship challenge.
The first channel uses the intrinsic definition from the challenge. The second is
the signed contraction with one dual, evaluated in one chart along the orbit. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace PhysicsCAS.December

open OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
open OAI.MathematicalPhysics.VacuumCollapse.CosmicCensorship
open Set Filter Polynomial PolynomialProbe CurvatureProbe
open scoped Topology ContDiff

variable {N : Mfd 4}

def orientedDual (G : Mat 4 4) (A : T4 4) : T4 4 :=
  fun i j k l => (-(Real.sqrt |G.det|)⁻¹ / 2) *
    ∑ u, ∑ v, ((1 : Mat 4 4).submatrix ![i,j,u,v] id).det * A u v k l

def pair (g : Lor N) (e : OpenPartialHomeomorph N (V 4)) (p : N) : ℂ :=
  let q := (g.inChart e).mat
  let R := Coord.riemann q (e p)
  ⟨g.kretsch p,Curvature.contract (orientedDual (q (e p)) R)
    (Curvature.raise (q (e p)) (Curvature.swapped R))⟩

/-- For every rotation of the two channels, levels and speeds can be
selected after fixing both the development and the singular trajectory.
One list of times works simultaneously for every tested polynomial degree. -/
def Resolves (f : ℝ → ℂ) (a : ℝ) :=
  ∀ w : ℂ, ‖w‖=1 →
    Trigger (turn w f) a ∧
    ∀ x L : ℕ → ℝ, Function.Injective x →
      ∃ τ, Record (turn w f) a x L τ ∧
        ∀ (d : ℕ) (P : ℕ → ℝ[X]), Degree d P →
          (∀ n < offset (d+1),
            read d P (turn w f (τ n)).re (turn w f (τ n)).im=0) →
          ∀ m ≤ d, P m=0

open PolynomialProbe.Robust.Relative

/-- Proportional error in the Euclidean norm of the true pair. The
threshold and the near-critical angular contribution to the sample size
are sharp. Away from the boundary a triangular budget suffices. -/
def RelativePlans (f : ℝ → ℂ) (a : ℝ) :=
  ∀ d : ℕ, 0<d → ∀ ρ : ℝ, 0≤ρ →
    ((∃ s : Finset ℝ, ↑s ⊆ Ioo a 0 ∧ resolves d ρ f s) ↔ ρ < Real.sin (Real.pi/(2*d))) ∧
    (∀ s : Finset ℝ, resolves d ρ f s → max (offset (d+1)) (Robust.Relative.count d ρ) ≤ s.card) ∧
    (ρ<threshold d → ∃ s : Finset ℝ, ↑s ⊆ Ioo a 0 ∧
      s.card≤offset d+Robust.Relative.count d ρ ∧ resolves d ρ f s) ∧
    (ρ<threshold (d+1) → ∃ s : Finset ℝ, ↑s ⊆ Ioo a 0 ∧
      s.card=offset (d+1) ∧ resolves d ρ f s) ∧
    (threshold d≤ρ → ∃ y : ℝ → ℂ, ∀ t,
      ‖y t-f t‖≤ρ*‖f t‖ ∧ Robust.test (aliasLaw d) (d+1) (y t)=0)

/-- On every final interval one can also plan a list that survives
independent absolute perturbations of each of the curvature pairs.
The list is selected after the error budget and before the perturbations. -/
def Plans (f : ℝ → ℂ) (a : ℝ) :=
  ∀ b < (0:ℝ), Resolves f (max a b) ∧ RelativePlans f (max a b) ∧
    ∀ E : ℕ → ℝ, (∀ i, 0≤E i) → ∃ τ, Robust.Successful f (max a b) E τ

def Sampled (g : Lor N) (M : Set N) (massive : Bool) :=
  ∃ a < (0:ℝ), ∃ γ : ℝ → Tangent N,
    g.GeoOn γ (Ioo a 0) ∧
    (∀ t ∈ Ioo a 0, (γ t).base ∈ M ∧ g.IsCausal (γ t) ∧ (γ t).vec ≠ 0 ∧
      g.normSq (γ t) = if massive then -1 else 0) ∧
    (∀ K : ℝ, ∃ᶠ t in 𝓝[<] (0:ℝ), K < t ^ 2 * |g.kretsch (γ t).base|) ∧
    ∃ e : OpenPartialHomeomorph N (V 4),
      CdOn N (flat 4) 3 e e.source ∧ CdOn (flat 4) N 3 e.symm e.target ∧
      MapsTo (fun t => (γ t).base) (Ioo a 0) e.source ∧
      Plans (fun t => pair g e (γ t).base) a

def CurvatureSampling :=
  ∀ᶠ j : ℕ in atTop, ∃ u, WideOpen j u ∧ u.Nonempty ∧
    ∀ d ∈ u, HasDev (fun _ g M σ =>
      g.PastComplete M ∧ (∀ x ∈ M, g.Seen M x) ∧ FiniteArrival g M ∧
      (∀ massive, Sampled g M massive) ∧ SmoothExtension g M σ) d

end PhysicsCAS.December
