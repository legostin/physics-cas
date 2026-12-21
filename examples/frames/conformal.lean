-- Algebraic checks of reduced frame constraints.
-- Tensor transformations, branch selection and analytic continuation are external.
import PhysicsCAS.Frames

open Polynomial
namespace Generated
set_option linter.unusedVariables false
set_option maxHeartbeats 12000000
set_option maxRecDepth 8192

private theorem check0 : ∀ x : ℝ, (36 : ℝ) * ((36 : ℝ) * (((6 : ℝ) + ((-1 : ℝ) * (x ^ 2))) ^ 2)) = ((36 : ℝ) + (x ^ 4) + ((-12 : ℝ) * (x ^ 2))) * (1296 : ℝ) := by
  intro x
  ring

private theorem check1 : ∀ r0 r1 r2 : ℝ, ((0 : ℝ) = (-864 : ℝ)) → False := by
  intro r0 r1 r2 h2
  linarith only [h2]

private theorem check2 : ∀ x : ℝ, (1 : ℝ) * (1 : ℝ) = (1 : ℝ) * (1 : ℝ) := by
  intro x
  ring

private theorem check3 : ∀ x : ℝ, (2 : ℝ) = (2 : ℝ) := by
  intro x
  ring

private theorem check4 : ∀ x : ℝ, (1 : ℝ) = (1 : ℝ) * (1 : ℝ) := by
  intro x
  ring

private theorem check5 : ∀ x : ℝ, (0 : ℝ) = (1 : ℝ) * (0 : ℝ) := by
  intro x
  ring

theorem frames :
    (∀ x : ℝ, (36 : ℝ) * ((36 : ℝ) * (((6 : ℝ) + ((-1 : ℝ) * (x ^ 2))) ^ 2)) = ((36 : ℝ) + (x ^ 4) + ((-12 : ℝ) * (x ^ 2))) * (1296 : ℝ)) ∧
    (∀ r0 r1 r2 : ℝ, ((0 : ℝ) = (-864 : ℝ)) → False) ∧
    (∀ x : ℝ, (1 : ℝ) * (1 : ℝ) = (1 : ℝ) * (1 : ℝ)) ∧
    (∀ x : ℝ, (2 : ℝ) = (2 : ℝ)) ∧
    (∀ x : ℝ, (1 : ℝ) = (1 : ℝ) * (1 : ℝ)) ∧
    (∀ x : ℝ, (0 : ℝ) = (1 : ℝ) * (0 : ℝ)) :=
  ⟨check0, check1, check2, check3, check4, check5⟩

end Generated
#print axioms Generated.frames
