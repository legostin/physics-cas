-- Rational comparisons of printed diagnostics. No formal enclosure of floating-point data.
import PhysicsCAS.Barrier

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

set_option maxHeartbeats 16000000
set_option maxRecDepth 24000

def claim0 : Prop :=
  0<(1:ℚ) ∧
  0<(1206053/5000000:ℚ) ∧
  0<(1638067/100000000:ℚ)

private theorem check0 : claim0 := by
  unfold claim0
  decide +kernel

def claim1 : Prop :=
  0<(219450433/100000000:ℚ) ∧
  0<(75341/1250000:ℚ) ∧
  0<(334483/100000000:ℚ)

private theorem check1 : claim1 := by
  unfold claim1
  decide +kernel

def claim2 : Prop :=
  0<(21097447/1000000000:ℚ) ∧ (-8165101/2000000000:ℚ)<0 ∧
  0<(251710239/250000000000:ℚ) ∧
  1<(1015510103/1000000000:ℚ) ∧
  (-20447969/200000000000000000000000000000000000000:ℚ)<0 ∧ (-468581823/10000000000000:ℚ)<0 ∧
  (78452363/25000000000000000000000000000000000000000000:ℚ)=(78452363/25000000000000000000000000000000000000000000:ℚ) ∧ 0<(78452363/25000000000000000000000000000000000000000000:ℚ)

private theorem check2 : claim2 := by
  unfold claim2
  decide +kernel

def claim3 : Prop :=
  0<(25000177/25000000:ℚ) ∧
  0<(603019/2500000:ℚ) ∧
  0<(1638043/100000000:ℚ)

private theorem check3 : claim3 := by
  unfold claim3
  decide +kernel

def claim4 : Prop :=
  0<(54862381/25000000:ℚ) ∧
  0<(241093/4000000:ℚ) ∧
  0<(1672429/500000000:ℚ)

private theorem check4 : claim4 := by
  unfold claim4
  decide +kernel

def claim5 : Prop :=
  (-638999/6250000000000000000000000000000000000:ℚ)<(0:ℚ) ∧
  (-46857627/1000000000000:ℚ)<(0:ℚ) ∧
  (15690323/5000000000000000000000000000000000000000000:ℚ)>(0:ℚ) ∧
  (-46857627/1000000000000:ℚ)<(0:ℚ)

private theorem check5 : claim5 := by
  unfold claim5
  decide +kernel

def claim6 : Prop :=
  (-234288135000000000000000000511183509677/5000000000000000000000000000000000000000000:ℚ)>(-292860168750000000000000000638999/6250000000000000000000000000000000000:ℚ) ∧
  0<(499976571/500000000:ℚ)

private theorem check6 : claim6 := by
  unfold claim6
  decide +kernel

theorem constraints : ((claim0 ∧ (claim1 ∧ claim2)) ∧ ((claim3 ∧ claim4) ∧ (claim5 ∧ claim6))) :=
  ⟨⟨check0, ⟨check1, check2⟩⟩, ⟨⟨check3, check4⟩, ⟨check5, check6⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms Barrier.positive
#print axioms Barrier.equality
#print axioms Barrier.control
#print axioms Barrier.profile
#print axioms Barrier.slack
#print axioms Barrier.envelope
#print axioms Barrier.turning
#print axioms Barrier.sensitivity
#print axioms Barrier.normal
