-- Refutations of compiled log inequalities by exact products.
-- The input translation, sign coverage and compatible fits are external.
import PhysicsCAS.Optics
set_option exponentiation.threshold 4096

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  (999/1000 : ℚ)^2 ≤ (501/500 : ℚ)^1 ∧ (501/500 : ℚ)^1 ≤ (1001/1000 : ℚ)^2

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  (999/1000 : ℚ)^2 ≤ (1 : ℚ) ∧ (1 : ℚ) ≤ (1001/1000 : ℚ)^2

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

def claim2 : Prop :=
  (999/1000 : ℚ)^2 ≤ (501/500 : ℚ)^1 ∧ (501/500 : ℚ)^1 ≤ (1001/1000 : ℚ)^2

private theorem check2 : claim2 := by
  unfold claim2
  norm_num

def claim3 : Prop :=
  (999/1000 : ℚ)^2 ≤ (1 : ℚ) ∧ (1 : ℚ) ≤ (1001/1000 : ℚ)^2

private theorem check3 : claim3 := by
  unfold claim3
  norm_num

def claim4 : Prop :=
  (999/1000 : ℚ)^2 ≤ (1 : ℚ) ∧ (1 : ℚ) ≤ (1001/1000 : ℚ)^2

private theorem check4 : claim4 := by
  unfold claim4
  norm_num

def claim5 : Prop :=
  (999/1000 : ℚ)^2 ≤ (1 : ℚ) ∧ (1 : ℚ) ≤ (1001/1000 : ℚ)^2

private theorem check5 : claim5 := by
  unfold claim5
  norm_num

def claim6 : Prop :=
  (149/100 : ℚ)^2 ≤ (1 : ℚ)^4 * (2999/2000 : ℚ)^2 * (2001/2000 : ℚ)^2 ∧ (1 : ℚ)^4 * (2999/2000 : ℚ)^2 * (2001/2000 : ℚ)^2 ≤ (151/100 : ℚ)^2

private theorem check6 : claim6 := by
  unfold claim6
  norm_num

def claim7 : Prop :=
  (6383009/7984609 : ℚ)^2 ≤ (2000/2999 : ℚ)^2 * (2001/2000 : ℚ)^2 * (501/500 : ℚ)^181 ∧ (2000/2999 : ℚ)^2 * (2001/2000 : ℚ)^2 * (501/500 : ℚ)^181 ≤ (237667/296867 : ℚ)^2

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

def claim8 : Prop :=
  (1081721/722081 : ℚ)^2 ≤ (5/4 : ℚ)^2 * (2000/2001 : ℚ)^2 * (501/500 : ℚ)^182 ∧ (5/4 : ℚ)^2 * (2000/2001 : ℚ)^2 * (501/500 : ℚ)^182 ≤ (119809/79769 : ℚ)^2

private theorem check8 : claim8 := by
  unfold claim8
  norm_num

def claim9 : Prop :=
  (273181/189931 : ℚ)^2 ≤ (4/5 : ℚ)^2 * (2999/2000 : ℚ)^2 * (501/500 : ℚ)^182 ∧ (4/5 : ℚ)^2 * (2999/2000 : ℚ)^2 * (501/500 : ℚ)^182 ≤ (62895311/43626061 : ℚ)^2

private theorem check9 : claim9 := by
  unfold claim9
  norm_num

def claim10 : Prop :=
  (31/25 : ℚ)^2 ≤ (5/4 : ℚ)^2 ∧ (5/4 : ℚ)^2 ≤ (63/50 : ℚ)^2

private theorem check10 : claim10 := by
  unfold claim10
  norm_num

def claim11 : Prop :=
  (99/100 : ℚ)^2 ≤ (2001/2000 : ℚ)^2 ∧ (2001/2000 : ℚ)^2 ≤ (101/100 : ℚ)^2

private theorem check11 : claim11 := by
  unfold claim11
  norm_num

theorem constraints : (((claim0 ∧ (claim1 ∧ claim2)) ∧ (claim3 ∧ (claim4 ∧ claim5))) ∧ ((claim6 ∧ (claim7 ∧ claim8)) ∧ (claim9 ∧ (claim10 ∧ claim11)))) :=
  ⟨⟨⟨check0, ⟨check1, check2⟩⟩, ⟨check3, ⟨check4, check5⟩⟩⟩, ⟨⟨check6, ⟨check7, check8⟩⟩, ⟨check9, ⟨check10, check11⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms Optics.axial
#print axioms Optics.reduce
#print axioms Optics.realize
#print axioms Optics.reflect
#print axioms Optics.paired
#print axioms Optics.gap
#print axioms Optics.exponents
#print axioms Optics.rigidity
#print axioms Optics.Bound.join
#print axioms Optics.Bound.repeatRow
#print axioms Optics.impossible
