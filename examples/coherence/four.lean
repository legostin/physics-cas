-- Identities for arbitrary source strengths, ambiguity witnesses and compiled LP facts.
-- Matrix construction, generic ranks, plan search and projection assembly are external.
import PhysicsCAS.Coherence

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ x0 x1 x2 x3 g0 g1 : ℝ, (30989888596532658515625 : ℝ) * (g1 * ((-534659/100000 : ℝ) * x0 + (-101977/100000 : ℝ) * x1 + (-11/540 : ℝ) * x2 + (17/135 : ℝ) * x3)) * (g0 * ((-722659/100000 : ℝ) * x0 + (-156357/100000 : ℝ) * x1 + (-176/21555 : ℝ) * x2 + (1088/21555 : ℝ) * x3)) + (-13300746916299150950692 : ℝ) * (g0 * ((-722659/100000 : ℝ) * x0 + (-156357/100000 : ℝ) * x1 + (-176/21555 : ℝ) * x2 + (1088/21555 : ℝ) * x3)) * (g1 * ((-1 : ℝ) * x1)) + (-27749971936389074646875 : ℝ) * (g0 * ((-722659/100000 : ℝ) * x0 + (-156357/100000 : ℝ) * x1 + (-176/21555 : ℝ) * x2 + (1088/21555 : ℝ) * x3)) * (g1 * ((-722659/100000 : ℝ) * x0 + (-156357/100000 : ℝ) * x1 + (-176/21555 : ℝ) * x2 + (1088/21555 : ℝ) * x3)) + (12959451389472112656250 : ℝ) * (g1 * ((-722659/100000 : ℝ) * x0 + (-156357/100000 : ℝ) * x1 + (-176/21555 : ℝ) * x2 + (1088/21555 : ℝ) * x3)) * (g0 * ((-6722399/2500000 : ℝ) * x0 + (-4839559/2500000 : ℝ) * x1 + (45854907049919/1468409530707000 : ℝ) * x2 + (-70866674531693/367102382676750 : ℝ) * x3)) = 0

private theorem check0 : claim0 := by
  unfold claim0
  intro x0 x1 x2 x3 g0 g1
  ring

def claim1 : Prop :=
  ∀ x0 x1 x2 x3 g0 g1 : ℝ, (30989888596532658515625 : ℝ) * (g1 * ((-534659/100000 : ℝ) * x0 + (-101977/100000 : ℝ) * x1 + (-11/540 : ℝ) * x2 + (17/135 : ℝ) * x3)) + (-13300746916299150950692 : ℝ) * (g1 * ((-1 : ℝ) * x1)) + (-27749971936389074646875 : ℝ) * (g1 * ((-722659/100000 : ℝ) * x0 + (-156357/100000 : ℝ) * x1 + (-176/21555 : ℝ) * x2 + (1088/21555 : ℝ) * x3)) + (12959451389472112656250 : ℝ) * (g1 * ((-6722399/2500000 : ℝ) * x0 + (-4839559/2500000 : ℝ) * x1 + (45854907049919/1468409530707000 : ℝ) * x2 + (-70866674531693/367102382676750 : ℝ) * x3)) = 0

private theorem check1 : claim1 := by
  unfold claim1
  intro x0 x1 x2 x3 g0 g1
  ring

def claim2 : Prop :=
  ((1 : ℝ) * ((-534659/100000 : ℝ) * (0 : ℝ) + (-101977/100000 : ℝ) * (0 : ℝ) + (-11/540 : ℝ) * (68 : ℝ) + (17/135 : ℝ) * (11 : ℝ))) = 0

private theorem check2 : claim2 := by
  unfold claim2
  norm_num

def claim3 : Prop :=
  ((1 : ℝ) * ((-722659/100000 : ℝ) * (0 : ℝ) + (-156357/100000 : ℝ) * (0 : ℝ) + (-176/21555 : ℝ) * (68 : ℝ) + (1088/21555 : ℝ) * (11 : ℝ))) = 0

private theorem check3 : claim3 := by
  unfold claim3
  norm_num

def claim4 : Prop :=
  ((1 : ℝ) * ((-1 : ℝ) * (0 : ℝ))) = 0

private theorem check4 : claim4 := by
  unfold claim4
  norm_num

def claim5 : Prop :=
  ((1 : ℝ) * ((-6722399/2500000 : ℝ) * (0 : ℝ) + (-4839559/2500000 : ℝ) * (0 : ℝ) + (45854907049919/1468409530707000 : ℝ) * (68 : ℝ) + (-70866674531693/367102382676750 : ℝ) * (11 : ℝ))) = 0

private theorem check5 : claim5 := by
  unfold claim5
  norm_num

def claim6 : Prop :=
  (-534659/100000 : ℝ) * (1167881218000/243499133 : ℝ) + (-101977/100000 : ℝ) * (-22000 : ℝ) + (17/135 : ℝ) * (98571435908796/4139485261 : ℝ) ≤ (210 : ℝ)

private theorem check6 : claim6 := by
  unfold claim6
  norm_num

def claim7 : Prop :=
  (534659/100000 : ℝ) * (1167881218000/243499133 : ℝ) + (101977/100000 : ℝ) * (-22000 : ℝ) + (-17/135 : ℝ) * (98571435908796/4139485261 : ℝ) ≤ (210 : ℝ)

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

def claim8 : Prop :=
  (-1 : ℝ) * (-22000 : ℝ) ≤ (22000 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  norm_num

def claim9 : Prop :=
  (1 : ℝ) * (-22000 : ℝ) ≤ (22000 : ℝ)

private theorem check9 : claim9 := by
  unfold claim9
  norm_num

def claim10 : Prop :=
  (-722659/100000 : ℝ) * (1167881218000/243499133 : ℝ) + (-156357/100000 : ℝ) * (-22000 : ℝ) + (1088/21555 : ℝ) * (98571435908796/4139485261 : ℝ) ≤ (940 : ℝ)

private theorem check10 : claim10 := by
  unfold claim10
  norm_num

def claim11 : Prop :=
  (722659/100000 : ℝ) * (1167881218000/243499133 : ℝ) + (156357/100000 : ℝ) * (-22000 : ℝ) + (-1088/21555 : ℝ) * (98571435908796/4139485261 : ℝ) ≤ (940 : ℝ)

private theorem check11 : claim11 := by
  unfold claim11
  norm_num

def claim12 : Prop :=
  (6722399/2500000 : ℝ) * (1167881218000/243499133 : ℝ) + (4839559/2500000 : ℝ) * (-22000 : ℝ) + (70866674531693/367102382676750 : ℝ) * (98571435908796/4139485261 : ℝ) ≤ (-1300837129536235637486271/51837805557888450625 : ℝ)

private theorem check12 : claim12 := by
  unfold claim12
  norm_num

def claim13 : Prop :=
  ∀ z0 z1 z2 z3 : ℝ, (534659/100000 : ℝ) * z0 + (101977/100000 : ℝ) * z1 + (11/540 : ℝ) * z2 + (-17/135 : ℝ) * z3 ≤ (210 : ℝ) →
  (-1 : ℝ) * z1 ≤ (22000 : ℝ) →
  (-722659/100000 : ℝ) * z0 + (-156357/100000 : ℝ) * z1 + (-176/21555 : ℝ) * z2 + (1088/21555 : ℝ) * z3 ≤ (940 : ℝ) →
  (-6722399/2500000 : ℝ) * z0 + (-4839559/2500000 : ℝ) * z1 + (45854907049919/1468409530707000 : ℝ) * z2 + (-70866674531693/367102382676750 : ℝ) * z3 ≤ (1300837129536235637486271/51837805557888450625 : ℝ)

private theorem check13 : claim13 := by
  unfold claim13
  intro z0 z1 z2 z3 h0 h1 h2
  linear_combination (56667224862231147/23697282540749006 : ℝ) * h0 + (6650373458149575475346/6479725694736056328125 : ℝ) * h1 + (8879991019644503887/4147024444631076050 : ℝ) * h2

def claim14 : Prop :=
  (0 : ℝ) ≤ (390 : ℝ)

private theorem check14 : claim14 := by
  unfold claim14
  norm_num

def claim15 : Prop :=
  (0 : ℝ) ≤ (330 : ℝ)

private theorem check15 : claim15 := by
  unfold claim15
  norm_num

def claim16 : Prop :=
  (0 : ℝ) ≤ (61/10 : ℝ)

private theorem check16 : claim16 := by
  unfold claim16
  norm_num

def claim17 : Prop :=
  (0 : ℝ) ≤ (91/10 : ℝ)

private theorem check17 : claim17 := by
  unfold claim17
  norm_num

def claim18 : Prop :=
  (0 : ℝ) ≤ (210 : ℝ)

private theorem check18 : claim18 := by
  unfold claim18
  norm_num

def claim19 : Prop :=
  (0 : ℝ) ≤ (36000 : ℝ)

private theorem check19 : claim19 := by
  unfold claim19
  norm_num

def claim20 : Prop :=
  (0 : ℝ) ≤ (8000 : ℝ)

private theorem check20 : claim20 := by
  unfold claim20
  norm_num

def claim21 : Prop :=
  (0 : ℝ) ≤ (630 : ℝ)

private theorem check21 : claim21 := by
  unfold claim21
  norm_num

def claim22 : Prop :=
  (0 : ℝ) ≤ (1250 : ℝ)

private theorem check22 : claim22 := by
  unfold claim22
  norm_num

def claim23 : Prop :=
  (-210 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check23 : claim23 := by
  unfold claim23
  norm_num

def claim24 : Prop :=
  (-8000 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check24 : claim24 := by
  unfold claim24
  norm_num

def claim25 : Prop :=
  (-36000 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check25 : claim25 := by
  unfold claim25
  norm_num

def claim26 : Prop :=
  (-1250 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check26 : claim26 := by
  unfold claim26
  norm_num

def claim27 : Prop :=
  (-630 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check27 : claim27 := by
  unfold claim27
  norm_num

def claim28 : Prop :=
  (1 : ℝ) * (1 : ℝ) ≤ (1 : ℝ)

private theorem check28 : claim28 := by
  unfold claim28
  norm_num

def claim29 : Prop :=
  (-1 : ℝ) * (1 : ℝ) ≤ (-1 : ℝ)

private theorem check29 : claim29 := by
  unfold claim29
  norm_num

def claim30 : Prop :=
  (-1 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check30 : claim30 := by
  unfold claim30
  norm_num

def claim31 : Prop :=
  (-1 : ℝ) * (1 : ℝ) + (1 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check31 : claim31 := by
  unfold claim31
  norm_num

def claim32 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 : ℝ, (1 : ℝ) * z5 ≤ (1 : ℝ) →
  (1 : ℝ) * z5 ≤ (1 : ℝ)

private theorem check32 : claim32 := by
  unfold claim32
  intro z0 z1 z2 z3 z4 z5 h0
  linear_combination (1 : ℝ) * h0

def claim33 : Prop :=
  (534659/100000 : ℝ) * (-378616352000/243499133 : ℝ) + (101977/100000 : ℝ) * (8000 : ℝ) + (-17/135 : ℝ) * (1799995954356/4139485261 : ℝ) + (-210 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check33 : claim33 := by
  unfold claim33
  norm_num

def claim34 : Prop :=
  (-534659/100000 : ℝ) * (-378616352000/243499133 : ℝ) + (-101977/100000 : ℝ) * (8000 : ℝ) + (17/135 : ℝ) * (1799995954356/4139485261 : ℝ) + (-210 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check34 : claim34 := by
  unfold claim34
  norm_num

def claim35 : Prop :=
  (1 : ℝ) * (8000 : ℝ) + (-8000 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check35 : claim35 := by
  unfold claim35
  norm_num

def claim36 : Prop :=
  (-1 : ℝ) * (8000 : ℝ) + (-36000 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check36 : claim36 := by
  unfold claim36
  norm_num

def claim37 : Prop :=
  (722659/100000 : ℝ) * (-378616352000/243499133 : ℝ) + (156357/100000 : ℝ) * (8000 : ℝ) + (-1088/21555 : ℝ) * (1799995954356/4139485261 : ℝ) + (-1250 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check37 : claim37 := by
  unfold claim37
  norm_num

def claim38 : Prop :=
  (-722659/100000 : ℝ) * (-378616352000/243499133 : ℝ) + (-156357/100000 : ℝ) * (8000 : ℝ) + (1088/21555 : ℝ) * (1799995954356/4139485261 : ℝ) + (-630 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check38 : claim38 := by
  unfold claim38
  norm_num

def claim39 : Prop :=
  (-6722399/2500000 : ℝ) * (-378616352000/243499133 : ℝ) + (-4839559/2500000 : ℝ) * (8000 : ℝ) + (-70866674531693/367102382676750 : ℝ) * (1799995954356/4139485261 : ℝ) ≤ (-590405267424605636809644/51837805557888450625 : ℝ)

private theorem check39 : claim39 := by
  unfold claim39
  norm_num

def claim40 : Prop :=
  ∀ z0 z1 z2 z3 z4 : ℝ, (-534659/100000 : ℝ) * z0 + (-101977/100000 : ℝ) * z1 + (-11/540 : ℝ) * z2 + (17/135 : ℝ) * z3 + (-210 : ℝ) * z4 ≤ (0 : ℝ) →
  (1 : ℝ) * z1 + (-8000 : ℝ) * z4 ≤ (0 : ℝ) →
  (722659/100000 : ℝ) * z0 + (156357/100000 : ℝ) * z1 + (176/21555 : ℝ) * z2 + (-1088/21555 : ℝ) * z3 + (-1250 : ℝ) * z4 ≤ (0 : ℝ) →
  (1 : ℝ) * z4 ≤ (1 : ℝ) →
  (6722399/2500000 : ℝ) * z0 + (4839559/2500000 : ℝ) * z1 + (-45854907049919/1468409530707000 : ℝ) * z2 + (70866674531693/367102382676750 : ℝ) * z3 ≤ (590405267424605636809644/51837805557888450625 : ℝ)

private theorem check40 : claim40 := by
  unfold claim40
  intro z0 z1 z2 z3 z4 h0 h1 h2 h3
  linear_combination (56667224862231147/23697282540749006 : ℝ) * h0 + (6650373458149575475346/6479725694736056328125 : ℝ) * h1 + (8879991019644503887/4147024444631076050 : ℝ) * h2 + (590405267424605636809644/51837805557888450625 : ℝ) * h3

def claim41 : Prop :=
  (534659/100000 : ℝ) * (1957146084000/243499133 : ℝ) + (101977/100000 : ℝ) * (-36000 : ℝ) + (-17/135 : ℝ) * (11702521633644/243499133 : ℝ) + (-210 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check41 : claim41 := by
  unfold claim41
  norm_num

def claim42 : Prop :=
  (-534659/100000 : ℝ) * (1957146084000/243499133 : ℝ) + (-101977/100000 : ℝ) * (-36000 : ℝ) + (17/135 : ℝ) * (11702521633644/243499133 : ℝ) + (-210 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check42 : claim42 := by
  unfold claim42
  norm_num

def claim43 : Prop :=
  (1 : ℝ) * (-36000 : ℝ) + (-8000 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check43 : claim43 := by
  unfold claim43
  norm_num

def claim44 : Prop :=
  (-1 : ℝ) * (-36000 : ℝ) + (-36000 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check44 : claim44 := by
  unfold claim44
  norm_num

def claim45 : Prop :=
  (722659/100000 : ℝ) * (1957146084000/243499133 : ℝ) + (156357/100000 : ℝ) * (-36000 : ℝ) + (-1088/21555 : ℝ) * (11702521633644/243499133 : ℝ) + (-1250 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check45 : claim45 := by
  unfold claim45
  norm_num

def claim46 : Prop :=
  (-722659/100000 : ℝ) * (1957146084000/243499133 : ℝ) + (-156357/100000 : ℝ) * (-36000 : ℝ) + (1088/21555 : ℝ) * (11702521633644/243499133 : ℝ) + (-630 : ℝ) * (1 : ℝ) ≤ (0 : ℝ)

private theorem check46 : claim46 := by
  unfold claim46
  norm_num

def claim47 : Prop :=
  (6722399/2500000 : ℝ) * (1957146084000/243499133 : ℝ) + (4839559/2500000 : ℝ) * (-36000 : ℝ) + (70866674531693/367102382676750 : ℝ) * (11702521633644/243499133 : ℝ) ≤ (-2011268991647865638162898/51837805557888450625 : ℝ)

private theorem check47 : claim47 := by
  unfold claim47
  norm_num

def claim48 : Prop :=
  ∀ z0 z1 z2 z3 z4 : ℝ, (534659/100000 : ℝ) * z0 + (101977/100000 : ℝ) * z1 + (11/540 : ℝ) * z2 + (-17/135 : ℝ) * z3 + (-210 : ℝ) * z4 ≤ (0 : ℝ) →
  (-1 : ℝ) * z1 + (-36000 : ℝ) * z4 ≤ (0 : ℝ) →
  (-722659/100000 : ℝ) * z0 + (-156357/100000 : ℝ) * z1 + (-176/21555 : ℝ) * z2 + (1088/21555 : ℝ) * z3 + (-630 : ℝ) * z4 ≤ (0 : ℝ) →
  (1 : ℝ) * z4 ≤ (1 : ℝ) →
  (-6722399/2500000 : ℝ) * z0 + (-4839559/2500000 : ℝ) * z1 + (45854907049919/1468409530707000 : ℝ) * z2 + (-70866674531693/367102382676750 : ℝ) * z3 ≤ (2011268991647865638162898/51837805557888450625 : ℝ)

private theorem check48 : claim48 := by
  unfold claim48
  intro z0 z1 z2 z3 z4 h0 h1 h2 h3
  linear_combination (56667224862231147/23697282540749006 : ℝ) * h0 + (6650373458149575475346/6479725694736056328125 : ℝ) * h1 + (8879991019644503887/4147024444631076050 : ℝ) * h2 + (2011268991647865638162898/51837805557888450625 : ℝ) * h3

theorem constraints : (((((claim0 ∧ (claim1 ∧ claim2)) ∧ (claim3 ∧ (claim4 ∧ claim5))) ∧ ((claim6 ∧ (claim7 ∧ claim8)) ∧ (claim9 ∧ (claim10 ∧ claim11)))) ∧ (((claim12 ∧ (claim13 ∧ claim14)) ∧ (claim15 ∧ (claim16 ∧ claim17))) ∧ ((claim18 ∧ (claim19 ∧ claim20)) ∧ (claim21 ∧ (claim22 ∧ claim23))))) ∧ ((((claim24 ∧ (claim25 ∧ claim26)) ∧ (claim27 ∧ (claim28 ∧ claim29))) ∧ ((claim30 ∧ (claim31 ∧ claim32)) ∧ (claim33 ∧ (claim34 ∧ claim35)))) ∧ (((claim36 ∧ (claim37 ∧ claim38)) ∧ (claim39 ∧ (claim40 ∧ claim41))) ∧ ((claim42 ∧ (claim43 ∧ claim44)) ∧ ((claim45 ∧ claim46) ∧ (claim47 ∧ claim48)))))) :=
  ⟨⟨⟨⟨⟨check0, ⟨check1, check2⟩⟩, ⟨check3, ⟨check4, check5⟩⟩⟩, ⟨⟨check6, ⟨check7, check8⟩⟩, ⟨check9, ⟨check10, check11⟩⟩⟩⟩, ⟨⟨⟨check12, ⟨check13, check14⟩⟩, ⟨check15, ⟨check16, check17⟩⟩⟩, ⟨⟨check18, ⟨check19, check20⟩⟩, ⟨check21, ⟨check22, check23⟩⟩⟩⟩⟩, ⟨⟨⟨⟨check24, ⟨check25, check26⟩⟩, ⟨check27, ⟨check28, check29⟩⟩⟩, ⟨⟨check30, ⟨check31, check32⟩⟩, ⟨check33, ⟨check34, check35⟩⟩⟩⟩, ⟨⟨⟨check36, ⟨check37, check38⟩⟩, ⟨check39, ⟨check40, check41⟩⟩⟩, ⟨⟨check42, ⟨check43, check44⟩⟩, ⟨⟨check45, check46⟩, ⟨check47, check48⟩⟩⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms Coherence.perspective
#print axioms Coherence.perturb
#print axioms Coherence.infer
#print axioms Coherence.mix
#print axioms Coherence.triangle
#print axioms Coherence.two_worlds
#print axioms Coherence.composition
#print axioms Campaign.error
