module

public import PhysicsCAS
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
Signals in normalized coordinates. No inference of physical units is made here.
-/
@[expose] public section
noncomputable section
namespace PhysicsCAS.Lab

variable {I : Set ℝ}

abbrev Curve (I : Set ℝ) := Signal I 1

def constant (c : ℝ) : Curve I := Signal.param 1 c

def product (a b : Curve I) : Curve I :=
  ⟨fun t => a.value t * b.value t, fun t => a.rate t * b.value t + a.value t * b.rate t,
    fun t ht => (a.derivative t ht).mul (b.derivative t ht)⟩

def raised (a : Curve I) (n : ℕ) : Curve I :=
  ⟨fun t => a.value t ^ n, fun t => n * a.value t ^ (n - 1) * a.rate t,
    fun t ht => (a.derivative t ht).pow n⟩

def reciprocal (a : Curve I) (h : ∀ t ∈ I, a.value t ≠ 0) : Curve I :=
  ⟨fun t => (a.value t)⁻¹, fun t => -a.rate t / a.value t ^ 2,
    fun t ht => (a.derivative t ht).inv (h t ht)⟩

theorem rate_eq (a b : Curve I) (ho : IsOpen I)
    (he : ∀ t ∈ I, a.value t = b.value t) {t : ℝ} (ht : t ∈ I) :
    a.rate t = b.rate t := by
  have he' : a.value =ᶠ[nhds t] b.value := Filter.eventually_of_mem (ho.mem_nhds ht) he
  exact (a.derivative t ht).unique ((b.derivative t ht).congr_of_eventuallyEq he')

end PhysicsCAS.Lab

-- A derivative may simplify directly to zero, require only ring normalization,
-- or require cancellation on the specified regular domain.
macro "lab_discharge " t:tactic : tactic =>
  `(tactic| $t <;> first | ring1 | (field_simp; done) | (field_simp; ring1))
