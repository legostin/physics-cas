module

public import PhysicsCAS.LocalInverse
public import PhysicsCAS.Dilation

/-! Logical implications of local enclosure certificates for matching two
observables. Quantization is a separate condition on both controls. -/
@[expose] public section
noncomputable section
namespace Matching
open Set Metric

theorem adjacent {x y z w : ℤ} (hz : FluxClass.image x y z)
    (hw : FluxClass.image x y w) (h : z < w) : z+8 ≤ w := by
  unfold FluxClass.image at hz hw
  omega

theorem next {x y z : ℤ} (h : FluxClass.image x y z) :
    FluxClass.image x y (z+8) ∧
    ∀ w, z < w → w < z+8 → ¬ FluxClass.image x y w := by
  refine ⟨by unfold FluxClass.image at h ⊢; omega,?_⟩
  intro w l u hw
  exact (not_le.mpr u) (adjacent h hw l)

theorem excludes {x z k : ℤ} (hk : k % 2 = 1) (h : FluxClass.image x 1 z)
    (l : (k:ℝ)-1 < x) (u : (x:ℝ) < k+1) : x = k := by
  have h₁ : k-1<x := by exact_mod_cast l
  have h₂ : x<k+1 := by exact_mod_cast u
  unfold FluxClass.image at h
  omega

theorem disjoint {α ι : Type*} {value : α → ℝ} {p : ι → α} {lo hi : ι → ℝ}
    (bounds : ∀ i, lo i ≤ value (p i) ∧ value (p i) ≤ hi i)
    (separate : ∀ i j, i ≠ j → hi i < lo j ∨ hi j < lo i) :
    Function.Injective (value ∘ p) ∧ Function.Injective p := by
  have inj : Function.Injective (value ∘ p) := by
    intro i j eq
    change value (p i) = value (p j) at eq
    by_contra h
    rcases separate i j h with u|u <;> linarith [bounds i,bounds j]
  exact ⟨inj,fun _ _ e => inj (congrArg value e)⟩

/-- At the same gauge coupling, the seventh period separates gravitational scales. -/
theorem distinguish {g P Q Z W : ℝ}
    (h₁ : g*P = Z/(2*Real.pi)) (h₂ : g*Q = W/(2*Real.pi)) (ne : Z ≠ W) : P ≠ Q := by
  intro h
  rw [h,h₂] at h₁
  exact ne ((div_left_inj₀ (by positivity : (2:ℝ)*Real.pi ≠ 0)).mp h₁.symm)

theorem curvature {α : Type*} {q : α → ℝ} {orig updated : α → ℝ}
    {m r T : ℝ} (h : ∀ x, m*q x ≤ orig x)
    (d : ∀ x, |updated x-orig x| ≤ T*r*q x) :
    ∀ x, (m-T*r)*q x ≤ updated x := by
  intro x
  linarith [(abs_le.mp (d x)).1,h x]

/-- For all values of the target, every box satisfying the uniform
bounds contains exactly one solution. The field minimum condition is
separate from non-singularity of this augmented Jacobian. -/
theorem uniform {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (goals : Set P) (f : P → E → E) (df : E → E →L[ℝ] E) (J : E ≃L[ℝ] E)
    {B eps err L R k : ℝ}
    (hr : 0 ≤ R) (hk : 0 ≤ k) (lt : k < 1)
    (bound : ‖J.symm.toContinuousLinearMap‖ ≤ B)
    (base : ∀ p ∈ goals, ‖f p 0‖ ≤ eps)
    (close : ‖df 0-J.toContinuousLinearMap‖ ≤ err)
    (d : ∀ p ∈ goals, ∀ x ∈ closedBall (0:E) R, HasFDerivAt (f p) (df x) x)
    (swing : ∀ x ∈ closedBall (0:E) R, ‖df x-df 0‖ ≤ L*R)
    (small : B*(err+L*R) ≤ k) (move : B*eps+k*R ≤ R) :
    ∀ p ∈ goals, ∃! x, x ∈ closedBall (0:E) R ∧ f p x = 0 :=
  fun p hp => (LocalInverse.isolate (f p) df J hr hk lt bound (base p hp)
    close (d p hp) swing small move).1

/-- Two independently isolated solutions can disprove identifiability
even when the local inverse in either neighbourhood is unique. -/
theorem ambiguity {α β γ : Type*} (read : α → β) (mass : α → γ)
    {x y : α} (same : read x = read y) (ne : mass x ≠ mass y) :
    ¬ ∃ g : β → γ, ∀ a, mass a = g (read a) := by
  rintro ⟨g,e⟩
  exact ne (by rw [e x,e y,same])

end Matching
