module

public import PhysicsCAS.CrossProbe
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1200000
@[expose] public section
noncomputable section
namespace Cross

variable {K : Type*} [Field K] [CharZero K]

/-! Sharp endpoints of the interval screening rule, and its physical
consequence. Inconclusive readings are not treated as a positive fit. -/

def Separates (l : List Band) (d : ℝ) :=
  Available .free l d ∧ ¬Available .plus l d ∧
    ¬Available .minus l d ∧ ¬Available .pure l d

theorem window (l : List Band) (d : ℝ) :
    Separates l d ↔ (cost .free l:ℝ) ≤ d ∧ d < (limit l:ℝ) := by
  simp only [Separates,threshold,not_le,limit,movingLimit,Rat.cast_min,lt_min_iff,and_assoc]

def Report (l : List Band) (a b c e : ℚ) :=
  (∀ d : ℝ, (Available .free l d ↔ a≤d) ∧ (Available .plus l d ↔ b≤d) ∧
    (Available .minus l d ↔ c≤d) ∧ (Available .pure l d ↔ e≤d) ∧
    (Separates l d ↔ a≤d ∧ d<(min (min b c) e : ℚ))) ∧
  (∀ {E : Type} [Field E] [CharZero E] (F : Frame E) (i : E) (Q : Sky E) (d : ℝ),
    Fixed F i → i^2= -1 → Planar F Q → Free F Q → Observed F i Q l d →
    (a≤d ∧
      (d<(min b c : ℚ) → (∀ A s, Maxwell F A → ¬Match Q A A s) ∧
        (Pair F Q ∨ Mixed F Q → Vanish i Q)) ∧
      (d<(min (min b c) e : ℚ) → ¬Vanish i Q ∧ ¬Mixed F Q ∧ ¬Pair F Q ∧
        TwoProducts F Q ∧ (HasRoots E → Triple F Q))))

theorem test (l : List Band) : Report l (cost .free l) (cost .plus l) (cost .minus l)
    (cost .pure l) := by
  refine ⟨fun d => ⟨threshold,threshold,threshold,threshold,window l d⟩,?_⟩
  intro E _ _ F i Q d f j p w o
  exact ⟨o.lower (c:=.free) trivial,o.forecast f j p w,o.exclude f j p w⟩

theorem summary {l : List Band} {a b c e : ℚ}
    (x : cost .free l=a) (y : cost .plus l=b) (z : cost .minus l=c) (w : cost .pure l=e) :
    Report l a b c e := by
  rw [←x,←y,←z,←w]
  exact test l

end Cross
