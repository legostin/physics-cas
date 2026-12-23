-- Polynomial realizations and projected powers, conditional on the mode assignments.
-- Classification, matching intervals and scattering numerics are external.
import PhysicsCAS.Channels

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (((2 : ℝ) + (z2^2) + ((4 : ℝ)*(z1^2)*(z0^2)))*((z0^2) + ((-1 : ℝ)*z3) + ((-2 : ℝ)*(z0^3)) + ((z1^2)*(z0^4))))+(((2 : ℝ) + (z2^2) + ((-6 : ℝ)*z0) + ((4 : ℝ)*(z1^2)*(z0^2)))*((z0^2) + ((-1 : ℝ)*z3) + ((-2 : ℝ)*(z0^3)) + ((z1^2)*(z0^4))))=((2 : ℝ)*((2 : ℝ) + (z2^2) + ((-3 : ℝ)*z0) + ((4 : ℝ)*(z1^2)*(z0^2)))*((z0^2) + ((-1 : ℝ)*z3) + ((-2 : ℝ)*(z0^3)) + ((z1^2)*(z0^4)))) ∧
    (((2 : ℝ) + (z2^2) + ((4 : ℝ)*(z1^2)*(z0^2)))*((z0^2) + ((-1 : ℝ)*z3) + ((-2 : ℝ)*(z0^3)) + ((z1^2)*(z0^4))))*(((2 : ℝ) + (z2^2) + ((-6 : ℝ)*z0) + ((4 : ℝ)*(z1^2)*(z0^2)))*((z0^2) + ((-1 : ℝ)*z3) + ((-2 : ℝ)*(z0^3)) + ((z1^2)*(z0^4))))-((2 : ℝ)*z1*z2*z0*((z0^2) + ((-1 : ℝ)*z3) + ((-2 : ℝ)*(z0^3)) + ((z1^2)*(z0^4))))^2=((((z0^2) + ((-1 : ℝ)*z3) + ((-2 : ℝ)*(z0^3)) + ((z1^2)*(z0^4)))^2)*((4 : ℝ) + (z2^4) + ((-12 : ℝ)*z0) + ((4 : ℝ)*(z2^2)) + ((-24 : ℝ)*(z1^2)*(z0^3)) + ((-6 : ℝ)*z0*(z2^2)) + ((16 : ℝ)*(z1^2)*(z0^2)) + ((16 : ℝ)*(z1^4)*(z0^4)) + ((4 : ℝ)*(z1^2)*(z2^2)*(z0^2))))

private theorem check0 : claim0 := by
  unfold claim0
  intro z0 z1 z2 z3
  constructor <;> ring

def claim1 : Prop :=
  ∀ p0 p1 p2 p3 p4 p5 p6 p7 : ℝ, ((4/5 : ℝ)*p0 + (1/5 : ℝ)*p1) = (3/4 : ℝ)*((1 : ℝ)*p0) + (1/4 : ℝ)*((1/5 : ℝ)*p0 + (4/5 : ℝ)*p1)

private theorem check1 : claim1 := by
  unfold claim1
  intro p0 p1 p2 p3 p4 p5 p6 p7
  ring

def claim2 : Prop :=
  ∀ p0 p1 p2 p3 p4 p5 p6 p7 : ℝ, ((5/7 : ℝ)*p1 + (2/7 : ℝ)*p2) = (-3/20 : ℝ)*((1 : ℝ)*p0) + (3/4 : ℝ)*((1/5 : ℝ)*p0 + (4/5 : ℝ)*p1) + (2/5 : ℝ)*((2/7 : ℝ)*p1 + (5/7 : ℝ)*p2)

private theorem check2 : claim2 := by
  unfold claim2
  intro p0 p1 p2 p3 p4 p5 p6 p7
  ring

def claim3 : Prop :=
  ∀ p0 p1 p2 p3 p4 p5 p6 p7 : ℝ, ((2/3 : ℝ)*p2 + (1/3 : ℝ)*p3) = (1/20 : ℝ)*((1 : ℝ)*p0) + (-1/4 : ℝ)*((1/5 : ℝ)*p0 + (4/5 : ℝ)*p1) + (7/10 : ℝ)*((2/7 : ℝ)*p1 + (5/7 : ℝ)*p2) + (1/2 : ℝ)*((1/3 : ℝ)*p2 + (2/3 : ℝ)*p3)

private theorem check3 : claim3 := by
  unfold claim3
  intro p0 p1 p2 p3 p4 p5 p6 p7
  ring

def claim4 : Prop :=
  ∀ p0 p1 p2 p3 p4 p5 p6 p7 : ℝ, ((7/11 : ℝ)*p3 + (4/11 : ℝ)*p4) = (-3/140 : ℝ)*((1 : ℝ)*p0) + (3/28 : ℝ)*((1/5 : ℝ)*p0 + (4/5 : ℝ)*p1) + (-3/10 : ℝ)*((2/7 : ℝ)*p1 + (5/7 : ℝ)*p2) + (9/14 : ℝ)*((1/3 : ℝ)*p2 + (2/3 : ℝ)*p3) + (4/7 : ℝ)*((4/11 : ℝ)*p3 + (7/11 : ℝ)*p4)

private theorem check4 : claim4 := by
  unfold claim4
  intro p0 p1 p2 p3 p4 p5 p6 p7
  ring

def claim5 : Prop :=
  ∀ p0 p1 p2 p3 p4 p5 p6 p7 : ℝ, ((8/13 : ℝ)*p4 + (5/13 : ℝ)*p5) = (3/280 : ℝ)*((1 : ℝ)*p0) + (-3/56 : ℝ)*((1/5 : ℝ)*p0 + (4/5 : ℝ)*p1) + (3/20 : ℝ)*((2/7 : ℝ)*p1 + (5/7 : ℝ)*p2) + (-9/28 : ℝ)*((1/3 : ℝ)*p2 + (2/3 : ℝ)*p3) + (33/56 : ℝ)*((4/11 : ℝ)*p3 + (7/11 : ℝ)*p4) + (5/8 : ℝ)*((5/13 : ℝ)*p4 + (8/13 : ℝ)*p5)

private theorem check5 : claim5 := by
  unfold claim5
  intro p0 p1 p2 p3 p4 p5 p6 p7
  ring

def claim6 : Prop :=
  ∀ p0 p1 p2 p3 p4 p5 p6 p7 : ℝ, ((3/5 : ℝ)*p5 + (2/5 : ℝ)*p6) = (-1/168 : ℝ)*((1 : ℝ)*p0) + (5/168 : ℝ)*((1/5 : ℝ)*p0 + (4/5 : ℝ)*p1) + (-1/12 : ℝ)*((2/7 : ℝ)*p1 + (5/7 : ℝ)*p2) + (5/28 : ℝ)*((1/3 : ℝ)*p2 + (2/3 : ℝ)*p3) + (-55/168 : ℝ)*((4/11 : ℝ)*p3 + (7/11 : ℝ)*p4) + (13/24 : ℝ)*((5/13 : ℝ)*p4 + (8/13 : ℝ)*p5) + (2/3 : ℝ)*((2/5 : ℝ)*p5 + (3/5 : ℝ)*p6)

private theorem check6 : claim6 := by
  unfold claim6
  intro p0 p1 p2 p3 p4 p5 p6 p7
  ring

def claim7 : Prop :=
  ∀ p0 p1 p2 p3 p4 p5 p6 p7 : ℝ, ((10/17 : ℝ)*p6 + (7/17 : ℝ)*p7) = (1/280 : ℝ)*((1 : ℝ)*p0) + (-1/56 : ℝ)*((1/5 : ℝ)*p0 + (4/5 : ℝ)*p1) + (1/20 : ℝ)*((2/7 : ℝ)*p1 + (5/7 : ℝ)*p2) + (-3/28 : ℝ)*((1/3 : ℝ)*p2 + (2/3 : ℝ)*p3) + (11/56 : ℝ)*((4/11 : ℝ)*p3 + (7/11 : ℝ)*p4) + (-13/40 : ℝ)*((5/13 : ℝ)*p4 + (8/13 : ℝ)*p5) + (1/2 : ℝ)*((2/5 : ℝ)*p5 + (3/5 : ℝ)*p6) + (7/10 : ℝ)*((7/17 : ℝ)*p6 + (10/17 : ℝ)*p7)

private theorem check7 : claim7 := by
  unfold claim7
  intro p0 p1 p2 p3 p4 p5 p6 p7
  ring

def claim8 : Prop :=
  ∀ p0 p1 p2 p3 p4 p5 p6 p7 : ℝ, (3 : ℝ)*(((1 : ℝ)*p0)-(0)) + (5 : ℝ)*(((1/5 : ℝ)*p0 + (4/5 : ℝ)*p1)-((4/5 : ℝ)*p0 + (1/5 : ℝ)*p1)) + (7 : ℝ)*(((2/7 : ℝ)*p1 + (5/7 : ℝ)*p2)-((5/7 : ℝ)*p1 + (2/7 : ℝ)*p2)) + (9 : ℝ)*(((1/3 : ℝ)*p2 + (2/3 : ℝ)*p3)-((2/3 : ℝ)*p2 + (1/3 : ℝ)*p3)) + (11 : ℝ)*(((4/11 : ℝ)*p3 + (7/11 : ℝ)*p4)-((7/11 : ℝ)*p3 + (4/11 : ℝ)*p4)) + (13 : ℝ)*(((5/13 : ℝ)*p4 + (8/13 : ℝ)*p5)-((8/13 : ℝ)*p4 + (5/13 : ℝ)*p5)) + (15 : ℝ)*(((2/5 : ℝ)*p5 + (3/5 : ℝ)*p6)-((3/5 : ℝ)*p5 + (2/5 : ℝ)*p6)) + (17 : ℝ)*(((7/17 : ℝ)*p6 + (10/17 : ℝ)*p7)-((10/17 : ℝ)*p6 + (7/17 : ℝ)*p7)) = (3 : ℝ)*p7

private theorem check8 : claim8 := by
  unfold claim8
  intro p0 p1 p2 p3 p4 p5 p6 p7
  ring

theorem constraints : claim0 ∧ claim1 ∧ claim2 ∧ claim3 ∧ claim4 ∧ claim5 ∧ claim6 ∧ claim7 ∧ claim8 :=
  ⟨check0, check1, check2, check3, check4, check5, check6, check7, check8⟩

end Generated
#print axioms Generated.constraints
#print axioms Channels.spectrum
#print axioms Channels.axial
#print axioms Channels.radial
#print axioms Channels.cancellation
#print axioms Channels.reciprocal
#print axioms Channels.power
#print axioms Channels.weights
#print axioms Channels.telescope
#print axioms Channels.nextPower
#print axioms Channels.difference
#print axioms Channels.latentError
#print axioms Channels.predictionError
#print axioms Channels.gain
#print axioms Channels.total
#print axioms Channels.obstruction
