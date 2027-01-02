module

public import Entropy

/-! A question about the six-body Schrödinger evolution.
Only the public problem vocabulary and the Gaussian convention are needed. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace PhysicsCAS.December
open Set Filter MeasureTheory
open scoped Topology ENNReal
open OAI.MathematicalPhysics

def Launch (ψ : ℝ → State) : Prop := (∀ h, ‖ψ h‖=1) ∧ Gaussian ψ

abbrev Evolution := ℝ → ℝ → State ≃ₗᵢ[ℂ] State

def Diverges (U : Evolution) (ψ : ℝ → State) : Prop :=
  ∀ J : Set ℝ, IsCompact J → 0 ∉ J → ∀ M : ℝ, ∀ᶠ h in 𝓝[>] (0:ℝ),
    ∀ t∈J, ∀ S : Set (Fin 6), S.Nonempty → Sᶜ.Nonempty →
      ENNReal.ofReal M ≤ NewtonianEntanglement.entanglement S (U h t (ψ h))

/-- The product family and the physical evolution are fixed before the choice of time. -/
def PrescribedReturn (U : Evolution) : Prop :=
    (∀ h>0, NewtonianEntanglement.Schrodinger (NewtonianEntanglement.potential mass)
      h (U h)) ∧
    ∃ (u : ℝ → Fin 6 → NewtonianEntanglement.Wave Particle) (φ : ℝ → State),
      (∀ h i, ‖u h i‖=1) ∧ (∀ h, φ h =ᵐ[volume] fun x => ∏ i, u h i (x i)) ∧
      Launch φ ∧ Diverges U φ ∧ (∀ S h, NewtonianEntanglement.entanglement S (φ h)=0) ∧
      ∀ τ : ℝ → ℝ, Tendsto τ (𝓝[>] 0) (𝓝 0) →
        ∃ ψ : ℝ → State, Launch ψ ∧ Diverges U ψ ∧
          ∀ h>0, U h (τ h) (ψ h) = φ h ∧
            ∀ S, NewtonianEntanglement.entanglement S (U h (τ h) (ψ h))=0

/-- A single family escapes every power law and any preassigned countable list
of cutoffs. The excluded interval around the exact return has arbitrary positive
radii indexed by the selected level. The estimate always includes the launch. -/
def NarrowReturn (U : Evolution) : Prop :=
  ∀ (b : ℕ → ℝ → ℝ), (∀ i, Tendsto (b i) (𝓝[>] 0) (𝓝 0)) →
    ∀ d : ℕ → ℝ, (∀ k, 0<d k) →
    ∃ (ψ : ℝ → State) (R : ℝ → ℕ) (τ : ℝ → ℝ),
      Launch ψ ∧ Diverges U ψ ∧ Tendsto R (𝓝[>] 0) atTop ∧
      (∀ h, τ h=1/(R h+1 : ℝ)) ∧ Tendsto τ (𝓝[>] 0) (𝓝 0) ∧
      (∀ i, ∀ᶠ h in 𝓝[>] (0:ℝ), b i h<τ h) ∧
      (∀ p : ℝ, 0<p → ∀ᶠ h in 𝓝[>] (0:ℝ), h^p<τ h) ∧
      (∀ h>0, ∀ S, NewtonianEntanglement.entanglement S (U h (τ h) (ψ h))=0) ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t : ℝ, (t=0 ∨ (|t|≤R h+1 ∧ d (R h)≤|t-τ h|)) →
        ∀ S : Set (Fin 6), S.Nonempty → Sᶜ.Nonempty →
          ENNReal.ofReal (R h+1 : ℝ) ≤ NewtonianEntanglement.entanglement S
            (U h t (ψ h))

end PhysicsCAS.December
