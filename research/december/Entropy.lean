module

public import OAI.MathematicalPhysics.NewtonianGravity.Five.NewtonianEntanglement
public import PhysicsCAS.GrowingTests

/-! Physics CAS corollary of sixBodyEntanglement.
A time window growing in both directions while its gap around zero shrinks. -/

set_option autoImplicit false
@[expose] public section
noncomputable section

namespace PhysicsCAS.December
open Set Filter MeasureTheory
open scoped Topology ENNReal
open OAI.MathematicalPhysics.NewtonianEntanglement

abbrev Space := Lab 6 3
abbrev Particle := EuclideanSpace ℝ (Fin 3)
abbrev State := Wave Space
def mass (_ : Fin 6) : ℝ := 1/6
def transform (x : Fin 6 → Particle) : Space :=
  WithLp.toLp 2 (fun i => Real.sqrt (mass i) • x i)

def Gaussian (ψ : ℝ → State) : Prop :=
  let law := Measure.pi fun _ : Fin 6 => ProbabilityTheory.stdGaussian Particle
  ∃ (target : ProbabilityMeasure (Space × Space))
    (family : ℝ → ProbabilityMeasure (Space × Space)),
    target.toMeasure = (law.prod law).map (Prod.map transform transform) ∧
    (∀ h > 0, (family h).toMeasure =
      husimi h (fun i => if i=0 then ψ h else 0)) ∧
    Tendsto family (𝓝[>] 0) (𝓝 target)

def window (k : ℕ) : Set ℝ :=
  {t | 1/(k+1 : ℝ)≤|t| ∧ |t|≤(k+1 : ℝ)}

theorem compactWindow (k : ℕ) : IsCompact (window k) ∧ 0∉window k := by
  have h : (0:ℝ)<1/(k+1 : ℝ) := by positivity
  constructor
  · have e : window k =
        Icc (-(k+1 : ℝ)) (-(1/(k+1 : ℝ))) ∪ Icc (1/(k+1 : ℝ)) (k+1 : ℝ) := by
      ext t
      simp only [mem_union,mem_Icc,window,mem_ofPred_eq]
      rcases le_total 0 t with v|v
      · rw [abs_of_nonneg v]
        constructor
        · exact fun p => .inr p
        rintro (q|q)
        · linarith only [h,v,q.2]
        exact q
      rw [abs_of_nonpos v]
      constructor
      · intro p
        left
        constructor <;> linarith only [p.1,p.2]
      rintro (q|q)
      · constructor <;> linarith only [q.1,q.2]
      linarith only [h,v,q.1]
    rw [e]
    exact isCompact_Icc.union isCompact_Icc
  intro w
  exact h.not_ge (by simpa only [abs_zero] using w.1)

/-- An explicit available budget. This is an upper bound for the selected level,
not a claim about a physical growth rate. -/
theorem budgetExists :
    Tendsto (fun h : ℝ => ⌊h⁻¹⌋₊) (𝓝[>] 0) atTop :=
  tendsto_nat_floor_atTop.comp tendsto_inv_nhdsGT_zero

theorem growingEntropy :
    ∃ U : ℝ → ℝ → State ≃ₗᵢ[ℂ] State,
      (∀ h>0, Schrodinger (potential mass) h (U h)) ∧
      (∃ (u : ℝ → Fin 6 → Wave Particle) (ψ : ℝ → State),
        (∀ h i, ‖u h i‖=1) ∧ (∀ h, ‖ψ h‖=1 ∧
          ψ h =ᵐ[volume] fun x => ∏ i, u h i (x i)) ∧
        Gaussian ψ ∧ ∀ S h, entanglement S (ψ h)=0) ∧
      ∀ ψ : ℝ → State, (∀ h, ‖ψ h‖=1) → Gaussian ψ →
        ∀ B : ℝ → ℕ, Tendsto B (𝓝[>] 0) atTop →
          ∃ R : ℝ → ℕ, Tendsto R (𝓝[>] 0) atTop ∧ (∀ h, R h≤B h) ∧
            ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t∈window (R h), ∀ S : Set (Fin 6),
              S.Nonempty → Sᶜ.Nonempty →
              ENNReal.ofReal (R h+1 : ℝ) ≤ entanglement S (U h t (ψ h)) := by
  obtain ⟨U,sch,launch,run⟩ := sixBodyEntanglement
  refine ⟨U,sch,launch,?_⟩
  intro ψ norm law B hb
  let P (k : ℕ) (h : ℝ) :=
    ∀ t∈window k, ∀ S : Set (Fin 6), S.Nonempty → Sᶜ.Nonempty →
      ENNReal.ofReal (k+1 : ℝ) ≤ entanglement S (U h t (ψ h))
  have tests : ∀ k, ∀ᶠ h in 𝓝[>] (0:ℝ), P k h := fun k =>
    run ψ norm law (window k) (compactWindow k).1 (compactWindow k).2 (k+1)
  obtain ⟨R,grow,cap,w⟩ := GrowingTests.select tests hb
  exact ⟨R,grow,cap,w.mono fun h y => y (R h) le_rfl⟩

end PhysicsCAS.December
