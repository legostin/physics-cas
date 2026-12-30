-- The Mellin inequality and the finite game are independent of the numerical shell algorithm.
-- Test the recorded endpoints and primal/dual arithmetic. Lattice counting is external.
import PhysicsCAS.Escape

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

set_option maxHeartbeats 16000000
set_option maxRecDepth 24000

def claim0 : Prop :=
  ((-1:ℚ)+(-32/61:ℚ)+(-22/61:ℚ)+(115/61:ℚ))=0 ∧
  -1≤(-1:ℚ) ∧
  -1≤(-32/61:ℚ) ∧
  -1≤(-22/61:ℚ) ∧
  -1≤(115/61:ℚ)

private theorem check0 : claim0 := by
  unfold claim0
  decide +kernel

def claim1 : Prop :=
  (-1:ℚ)= -1 ∧
  (2123/222:ℚ)≤(585/61:ℚ) ∧
  ((262/305:ℚ)+(32/305:ℚ)+(11/305:ℚ)+(0:ℚ))=1 ∧
  0≤(262/305:ℚ) ∧
  0≤(32/305:ℚ) ∧
  0≤(11/305:ℚ) ∧
  0≤(0:ℚ)

private theorem check1 : claim1 := by
  unfold claim1
  decide +kernel

def claim2 : Prop :=
  -((14:ℚ)*(-1:ℚ)+(1:ℚ)*(-32/61:ℚ)+(2:ℚ)*(-22/61:ℚ)+(3:ℚ)*(115/61:ℚ))=(585/61:ℚ)

private theorem check2 : claim2 := by
  unfold claim2
  decide +kernel

def claim3 : Prop :=
  -((2:ℚ)*(-1:ℚ)+(16:ℚ)*(-32/61:ℚ)+(3:ℚ)*(-22/61:ℚ)+(1:ℚ)*(115/61:ℚ))=(585/61:ℚ)

private theorem check3 : claim3 := by
  unfold claim3
  decide +kernel

def claim4 : Prop :=
  -((2:ℚ)*(-1:ℚ)+(5:ℚ)*(-32/61:ℚ)+(19:ℚ)*(-22/61:ℚ)+(1:ℚ)*(115/61:ℚ))=(585/61:ℚ)

private theorem check4 : claim4 := by
  unfold claim4
  decide +kernel

def claim5 : Prop :=
  -((1:ℚ)*(-1:ℚ)+(3:ℚ)*(-22/61:ℚ)+(17:ℚ)*(115/61:ℚ))<(585/61:ℚ)

private theorem check5 : claim5 := by
  unfold claim5
  decide +kernel

def claim6 : Prop :=
  (585/61:ℚ)≤((262/305:ℚ)*(16:ℚ)+(32/305:ℚ)*(-42:ℚ)+(11/305:ℚ)*(7:ℚ))

private theorem check6 : claim6 := by
  unfold claim6
  decide +kernel

def claim7 : Prop :=
  (585/61:ℚ)≤((262/305:ℚ)*(12:ℚ)+(32/305:ℚ)*(10:ℚ)+(11/305:ℚ)*(-49:ℚ))

private theorem check7 : claim7 := by
  unfold claim7
  decide +kernel

def claim8 : Prop :=
  (585/61:ℚ)≤((262/305:ℚ)*(8:ℚ)+(32/305:ℚ)*(18:ℚ)+(11/305:ℚ)*(23:ℚ))

private theorem check8 : claim8 := by
  unfold claim8
  decide +kernel

def claim9 : Prop :=
  ((-11/13:ℚ)+(-1:ℚ)+(37/13:ℚ)+(-1:ℚ))=0 ∧
  -1≤(-11/13:ℚ) ∧
  -1≤(37/13:ℚ)

private theorem check9 : claim9 := by
  unfold claim9
  decide +kernel

def claim10 : Prop :=
  (2123/222:ℚ)≤(132/13:ℚ) ∧
  ((1/13:ℚ)+(12/13:ℚ)+(0:ℚ)+(0:ℚ))=1 ∧
  0≤(1/13:ℚ) ∧
  0≤(12/13:ℚ)

private theorem check10 : claim10 := by
  unfold claim10
  decide +kernel

def claim11 : Prop :=
  -((14:ℚ)*(-11/13:ℚ)+(1:ℚ)*(-1:ℚ)+(2:ℚ)*(37/13:ℚ)+(3:ℚ)*(-1:ℚ))=(132/13:ℚ)

private theorem check11 : claim11 := by
  unfold claim11
  decide +kernel

def claim12 : Prop :=
  -((2:ℚ)*(-11/13:ℚ)+(16:ℚ)*(-1:ℚ)+(3:ℚ)*(37/13:ℚ)+(1:ℚ)*(-1:ℚ))=(132/13:ℚ)

private theorem check12 : claim12 := by
  unfold claim12
  decide +kernel

def claim13 : Prop :=
  -((2:ℚ)*(-11/13:ℚ)+(5:ℚ)*(-1:ℚ)+(19:ℚ)*(37/13:ℚ)+(1:ℚ)*(-1:ℚ))<(132/13:ℚ)

private theorem check13 : claim13 := by
  unfold claim13
  decide +kernel

def claim14 : Prop :=
  -((1:ℚ)*(-11/13:ℚ)+(3:ℚ)*(37/13:ℚ)+(17:ℚ)*(-1:ℚ))<(132/13:ℚ)

private theorem check14 : claim14 := by
  unfold claim14
  decide +kernel

def claim15 : Prop :=
  (132/13:ℚ)≤((1/13:ℚ)*(-36:ℚ)+(12/13:ℚ)*(14:ℚ))

private theorem check15 : claim15 := by
  unfold claim15
  decide +kernel

def claim16 : Prop :=
  (132/13:ℚ)≤((1/13:ℚ)*(12:ℚ)+(12/13:ℚ)*(10:ℚ))

private theorem check16 : claim16 := by
  unfold claim16
  decide +kernel

def claim17 : Prop :=
  (132/13:ℚ)≤((1/13:ℚ)*(8:ℚ)+(12/13:ℚ)*(18:ℚ))

private theorem check17 : claim17 := by
  unfold claim17
  decide +kernel

def claim18 : Prop :=
  ((-69/104:ℚ)+(643/312:ℚ)+(-1:ℚ)+(-31/78:ℚ))=0 ∧
  -1≤(-69/104:ℚ) ∧
  -1≤(643/312:ℚ) ∧
  -1≤(-31/78:ℚ)

private theorem check18 : claim18 := by
  unfold claim18
  decide +kernel

def claim19 : Prop :=
  (2123/222:ℚ)≤(3251/312:ℚ) ∧
  ((47/312:ℚ)+(0:ℚ)+(73/104:ℚ)+(23/156:ℚ))=1 ∧
  0≤(47/312:ℚ) ∧
  0≤(73/104:ℚ) ∧
  0≤(23/156:ℚ)

private theorem check19 : claim19 := by
  unfold claim19
  decide +kernel

def claim20 : Prop :=
  -((14:ℚ)*(-69/104:ℚ)+(1:ℚ)*(643/312:ℚ)+(2:ℚ)*(-1:ℚ)+(3:ℚ)*(-31/78:ℚ))=(3251/312:ℚ)

private theorem check20 : claim20 := by
  unfold claim20
  decide +kernel

def claim21 : Prop :=
  -((2:ℚ)*(-69/104:ℚ)+(16:ℚ)*(643/312:ℚ)+(3:ℚ)*(-1:ℚ)+(1:ℚ)*(-31/78:ℚ))<(3251/312:ℚ)

private theorem check21 : claim21 := by
  unfold claim21
  decide +kernel

def claim22 : Prop :=
  -((2:ℚ)*(-69/104:ℚ)+(5:ℚ)*(643/312:ℚ)+(19:ℚ)*(-1:ℚ)+(1:ℚ)*(-31/78:ℚ))=(3251/312:ℚ)

private theorem check22 : claim22 := by
  unfold claim22
  decide +kernel

def claim23 : Prop :=
  -((1:ℚ)*(-69/104:ℚ)+(3:ℚ)*(-1:ℚ)+(17:ℚ)*(-31/78:ℚ))=(3251/312:ℚ)

private theorem check23 : claim23 := by
  unfold claim23
  decide +kernel

def claim24 : Prop :=
  (3251/312:ℚ)≤((47/312:ℚ)*(-36:ℚ)+(73/104:ℚ)*(19:ℚ)+(23/156:ℚ)*(17:ℚ))

private theorem check24 : claim24 := by
  unfold claim24
  decide +kernel

def claim25 : Prop :=
  (3251/312:ℚ)≤((47/312:ℚ)*(16:ℚ)+(73/104:ℚ)*(7:ℚ)+(23/156:ℚ)*(21:ℚ))

private theorem check25 : claim25 := by
  unfold claim25
  decide +kernel

def claim26 : Prop :=
  (3251/312:ℚ)≤((47/312:ℚ)*(8:ℚ)+(73/104:ℚ)*(23:ℚ)+(23/156:ℚ)*(-47:ℚ))

private theorem check26 : claim26 := by
  unfold claim26
  decide +kernel

def claim27 : Prop :=
  ((-88/111:ℚ)+(-211/222:ℚ)+(203/74:ℚ)+(-1:ℚ))=0 ∧
  -1≤(-88/111:ℚ) ∧
  -1≤(-211/222:ℚ) ∧
  -1≤(203/74:ℚ)

private theorem check27 : claim27 := by
  unfold claim27
  decide +kernel

def claim28 : Prop :=
  (2123/222:ℚ)≤(2123/222:ℚ) ∧
  ((29/222:ℚ)+(19/111:ℚ)+(0:ℚ)+(155/222:ℚ))=1 ∧
  0≤(29/222:ℚ) ∧
  0≤(19/111:ℚ) ∧
  0≤(155/222:ℚ)

private theorem check28 : claim28 := by
  unfold claim28
  decide +kernel

def claim29 : Prop :=
  -((14:ℚ)*(-88/111:ℚ)+(1:ℚ)*(-211/222:ℚ)+(2:ℚ)*(203/74:ℚ)+(3:ℚ)*(-1:ℚ))=(2123/222:ℚ)

private theorem check29 : claim29 := by
  unfold claim29
  decide +kernel

def claim30 : Prop :=
  -((2:ℚ)*(-88/111:ℚ)+(16:ℚ)*(-211/222:ℚ)+(3:ℚ)*(203/74:ℚ)+(1:ℚ)*(-1:ℚ))=(2123/222:ℚ)

private theorem check30 : claim30 := by
  unfold claim30
  decide +kernel

def claim31 : Prop :=
  -((2:ℚ)*(-88/111:ℚ)+(5:ℚ)*(-211/222:ℚ)+(19:ℚ)*(203/74:ℚ)+(1:ℚ)*(-1:ℚ))<(2123/222:ℚ)

private theorem check31 : claim31 := by
  unfold claim31
  decide +kernel

def claim32 : Prop :=
  -((1:ℚ)*(-88/111:ℚ)+(3:ℚ)*(203/74:ℚ)+(17:ℚ)*(-1:ℚ))=(2123/222:ℚ)

private theorem check32 : claim32 := by
  unfold claim32
  decide +kernel

def claim33 : Prop :=
  (2123/222:ℚ)≤((29/222:ℚ)*(-36:ℚ)+(19/111:ℚ)*(14:ℚ)+(155/222:ℚ)*(17:ℚ))

private theorem check33 : claim33 := by
  unfold claim33
  decide +kernel

def claim34 : Prop :=
  (2123/222:ℚ)≤((29/222:ℚ)*(16:ℚ)+(19/111:ℚ)*(-42:ℚ)+(155/222:ℚ)*(21:ℚ))

private theorem check34 : claim34 := by
  unfold claim34
  decide +kernel

def claim35 : Prop :=
  (2123/222:ℚ)≤((29/222:ℚ)*(12:ℚ)+(19/111:ℚ)*(10:ℚ)+(155/222:ℚ)*(9:ℚ))

private theorem check35 : claim35 := by
  unfold claim35
  decide +kernel

def claim36 : Prop :=
  (2123/222:ℚ)=(2123/222:ℚ)

private theorem check36 : claim36 := by
  unfold claim36
  decide +kernel

def claim37 : Prop :=
  8<(2123/222:ℚ)

private theorem check37 : claim37 := by
  unfold claim37
  decide +kernel

theorem constraints : (((((claim0 ∧ claim1) ∧ (claim2 ∧ claim3)) ∧ ((claim4 ∧ claim5) ∧ (claim6 ∧ (claim7 ∧ claim8)))) ∧ (((claim9 ∧ claim10) ∧ (claim11 ∧ (claim12 ∧ claim13))) ∧ ((claim14 ∧ claim15) ∧ (claim16 ∧ (claim17 ∧ claim18))))) ∧ ((((claim19 ∧ claim20) ∧ (claim21 ∧ claim22)) ∧ ((claim23 ∧ claim24) ∧ (claim25 ∧ (claim26 ∧ claim27)))) ∧ (((claim28 ∧ claim29) ∧ (claim30 ∧ (claim31 ∧ claim32))) ∧ ((claim33 ∧ claim34) ∧ (claim35 ∧ (claim36 ∧ claim37)))))) :=
  ⟨⟨⟨⟨⟨check0, check1⟩, ⟨check2, check3⟩⟩, ⟨⟨check4, check5⟩, ⟨check6, ⟨check7, check8⟩⟩⟩⟩, ⟨⟨⟨check9, check10⟩, ⟨check11, ⟨check12, check13⟩⟩⟩, ⟨⟨check14, check15⟩, ⟨check16, ⟨check17, check18⟩⟩⟩⟩⟩, ⟨⟨⟨⟨check19, check20⟩, ⟨check21, check22⟩⟩, ⟨⟨check23, check24⟩, ⟨check25, ⟨check26, check27⟩⟩⟩⟩, ⟨⟨⟨check28, check29⟩, ⟨check30, ⟨check31, check32⟩⟩⟩, ⟨⟨check33, check34⟩, ⟨check35, ⟨check36, check37⟩⟩⟩⟩⟩⟩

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
