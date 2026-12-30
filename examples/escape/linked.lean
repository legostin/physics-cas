-- The Mellin inequality and the finite game are independent of the numerical shell algorithm.
-- Test the recorded endpoints and primal/dual arithmetic. Lattice counting is external.
import PhysicsCAS.Escape

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

set_option maxHeartbeats 16000000
set_option maxRecDepth 24000

def claim0 : Prop :=
  ((-1:ℚ)+(1/3:ℚ)+(1/3:ℚ)+(1/3:ℚ))=0 ∧
  -1≤(-1:ℚ) ∧
  -1≤(1/3:ℚ) ∧
  -1≤(1/3:ℚ) ∧
  -1≤(1/3:ℚ)

private theorem check0 : claim0 := by
  unfold claim0
  decide +kernel

def claim1 : Prop :=
  (-1:ℚ)= -1 ∧
  (28/3:ℚ)≤(28/3:ℚ) ∧
  ((1/3:ℚ)+(1/3:ℚ)+(1/3:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ))=1 ∧
  0≤(1/3:ℚ) ∧
  0≤(1/3:ℚ) ∧
  0≤(1/3:ℚ) ∧
  0≤(0:ℚ) ∧
  0≤(0:ℚ) ∧
  0≤(0:ℚ) ∧
  0≤(0:ℚ) ∧
  0≤(0:ℚ) ∧
  0≤(0:ℚ) ∧
  0≤(0:ℚ) ∧
  0≤(0:ℚ) ∧
  0≤(0:ℚ)

private theorem check1 : claim1 := by
  unfold claim1
  decide +kernel

def claim2 : Prop :=
  -((7:ℚ)*(-1:ℚ)+(-7:ℚ)*(1/3:ℚ))=(28/3:ℚ)

private theorem check2 : claim2 := by
  unfold claim2
  decide +kernel

def claim3 : Prop :=
  -((-7:ℚ)*(-1:ℚ)+(7:ℚ)*(1/3:ℚ))<(28/3:ℚ)

private theorem check3 : claim3 := by
  unfold claim3
  decide +kernel

def claim4 : Prop :=
  -((7:ℚ)*(1/3:ℚ)+(-7:ℚ)*(1/3:ℚ))<(28/3:ℚ)

private theorem check4 : claim4 := by
  unfold claim4
  decide +kernel

def claim5 : Prop :=
  -((-7:ℚ)*(1/3:ℚ)+(7:ℚ)*(1/3:ℚ))<(28/3:ℚ)

private theorem check5 : claim5 := by
  unfold claim5
  decide +kernel

def claim6 : Prop :=
  (28/3:ℚ)≤((1/3:ℚ)*(28:ℚ))

private theorem check6 : claim6 := by
  unfold claim6
  decide +kernel

def claim7 : Prop :=
  ((1/3:ℚ)+(-1:ℚ)+(1/3:ℚ)+(1/3:ℚ))=0

private theorem check7 : claim7 := by
  unfold claim7
  decide +kernel

def claim8 : Prop :=
  ((0:ℚ)+(0:ℚ)+(0:ℚ)+(1/3:ℚ)+(1/3:ℚ)+(1/3:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ))=1

private theorem check8 : claim8 := by
  unfold claim8
  decide +kernel

def claim9 : Prop :=
  -((7:ℚ)*(1/3:ℚ)+(-7:ℚ)*(-1:ℚ))<(28/3:ℚ)

private theorem check9 : claim9 := by
  unfold claim9
  decide +kernel

def claim10 : Prop :=
  -((-7:ℚ)*(1/3:ℚ)+(7:ℚ)*(-1:ℚ))=(28/3:ℚ)

private theorem check10 : claim10 := by
  unfold claim10
  decide +kernel

def claim11 : Prop :=
  ((1/3:ℚ)+(1/3:ℚ)+(-1:ℚ)+(1/3:ℚ))=0

private theorem check11 : claim11 := by
  unfold claim11
  decide +kernel

def claim12 : Prop :=
  ((0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(1/3:ℚ)+(1/3:ℚ)+(1/3:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ))=1

private theorem check12 : claim12 := by
  unfold claim12
  decide +kernel

def claim13 : Prop :=
  ((1/3:ℚ)+(1/3:ℚ)+(1/3:ℚ)+(-1:ℚ))=0

private theorem check13 : claim13 := by
  unfold claim13
  decide +kernel

def claim14 : Prop :=
  ((0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(0:ℚ)+(1/3:ℚ)+(1/3:ℚ)+(1/3:ℚ))=1

private theorem check14 : claim14 := by
  unfold claim14
  decide +kernel

def claim15 : Prop :=
  (28/3:ℚ)=(28/3:ℚ)

private theorem check15 : claim15 := by
  unfold claim15
  decide +kernel

def claim16 : Prop :=
  8<(28/3:ℚ)

private theorem check16 : claim16 := by
  unfold claim16
  decide +kernel

theorem constraints : ((((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) ∧ ((claim4 ∧ claim5) ∧ (claim6 ∧ claim7))) ∧ (((claim8 ∧ claim9) ∧ (claim10 ∧ claim11)) ∧ ((claim12 ∧ claim13) ∧ (claim14 ∧ (claim15 ∧ claim16))))) :=
  ⟨⟨⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩, ⟨⟨check4, check5⟩, ⟨check6, check7⟩⟩⟩, ⟨⟨⟨check8, check9⟩, ⟨check10, check11⟩⟩, ⟨⟨check12, check13⟩, ⟨check14, ⟨check15, check16⟩⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms SubsetMeans.support
#print axioms SubsetMeans.compare
#print axioms SubsetMeans.balance
#print axioms SubsetMeans.centered
#print axioms SubsetMeans.omitted
#print axioms SubsetMeans.recount
#print axioms SubsetMeans.bound
#print axioms ShapeBound.product
#print axioms ShapeBound.aligned
#print axioms ShapeBound.major
#print axioms ShapeBound.global
#print axioms ShapeBound.stabilize
#print axioms ShapeBound.sharp
#print axioms EscapeLaw.factors
#print axioms EscapeLaw.reduction
#print axioms EscapeLaw.threshold
#print axioms EscapeLaw.insufficient
#print axioms EscapeLaw.dual
#print axioms EscapeLaw.jensen
#print axioms MellinBox.gamma
#print axioms MellinBox.expand
#print axioms MellinBox.transform
#print axioms MellinBox.mass
#print axioms RadialSeries.monotone
#print axioms RadialSeries.uniform
#print axioms RadialSeries.bound
#print axioms RadialSeries.convergence
#print axioms Rectangular.gamma
#print axioms Rectangular.converge
#print axioms Rectangular.center
#print axioms Rectangular.at_zero
#print axioms Rectangular.stable
#print axioms Rectangular.unstable
