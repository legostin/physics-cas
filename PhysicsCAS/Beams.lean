module

public import PhysicsCAS.BeamSchedule

/-! Weak plane waves, optical recovery and exact measurement schedules. -/
@[expose] public section
noncomputable section
namespace Beam
open Set

/-- This description isolates the strict edge of the analytic budget.
A smaller n is outside this proof, without any physical exclusion. -/
theorem threshold {e : ℝ} (he : 0<e) (hu : e≤1) :
    ∀ n : ℝ, (∃ d, Budget n e d) ↔ 34+2*e^2<n :=
  fun _ => budgets he hu

theorem family {n e d : ℝ} (h : Budget n e d) :
    ∃! a, a ∈ Ioc (0:ℝ) d ∧ output (shade n) e a=prim (mean (shape n) e) 1 ∧
      ∃ k E M, Realized n e a (shape n) (shade n) k E M :=
  realize h (makeGate h.side)

end Beam
