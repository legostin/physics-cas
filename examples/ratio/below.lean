-- Upper witnesses and sharpness apply only to the strict polynomial tests.
import PhysicsCAS.Ratio

noncomputable section
namespace Generated
set_option maxHeartbeats 13000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false

def fRoot (x0 x1 x2 x3 : ℝ) :=
    (401517/166375 : ℝ) * x0^3 +
    (1502757/166375 : ℝ) * x0^2 * x1 +
    (-2216178/166375 : ℝ) * x0^2 * x2 +
    (812397/332750 : ℝ) * x0^2 * x3 +
    (2003524/166375 : ℝ) * x0 * x1^2 +
    (-2546917/166375 : ℝ) * x0 * x1 * x2 +
    (5223483/332750 : ℝ) * x0 * x1 * x3 +
    (858259/166375 : ℝ) * x0 * x2^2 +
    (2429334/166375 : ℝ) * x0 * x2 * x3 +
    (1015567/332750 : ℝ) * x0 * x3^2 +
    (709031/166375 : ℝ) * x1^3 +
    (1399278/166375 : ℝ) * x1^2 * x2 +
    (3244764/166375 : ℝ) * x1^2 * x3 +
    (9825113/166375 : ℝ) * x1 * x2^2 +
    (8456988/166375 : ℝ) * x1 * x2 * x3 +
    (2822969/332750 : ℝ) * x1 * x3^2 +
    (8802116/166375 : ℝ) * x2^3 +
    (7293424/166375 : ℝ) * x2^2 * x3 +
    (1953262/166375 : ℝ) * x2 * x3^2 +
    (170352/166375 : ℝ) * x3^3

def gRoot (x0 x1 x2 x3 : ℝ) :=
    (-254908/166375 : ℝ) * x0^3 +
    (1529982/166375 : ℝ) * x0^2 * x1 +
    (2424172/166375 : ℝ) * x0^2 * x2 +
    (1828797/332750 : ℝ) * x0^2 * x3 +
    (4000024/166375 : ℝ) * x0 * x1^2 +
    (1984533/166375 : ℝ) * x0 * x1 * x2 +
    (6239883/332750 : ℝ) * x0 * x1 * x3 +
    (-7200341/166375 : ℝ) * x0 * x2^2 +
    (396534/166375 : ℝ) * x0 * x2 * x3 +
    (1015567/332750 : ℝ) * x0 * x3^2 +
    (-658269/166375 : ℝ) * x1^3 +
    (-8099222/166375 : ℝ) * x1^2 * x2 +
    (2228364/166375 : ℝ) * x1^2 * x3 +
    (-6292087/166375 : ℝ) * x1 * x2^2 +
    (4391388/166375 : ℝ) * x1 * x2 * x3 +
    (2822969/332750 : ℝ) * x1 * x3^2 +
    (8802116/166375 : ℝ) * x2^3 +
    (7293424/166375 : ℝ) * x2^2 * x3 +
    (1953262/166375 : ℝ) * x2 * x3^2 +
    (170352/166375 : ℝ) * x3^3

def fRootL (x0 x1 x2 x3 : ℝ) :=
    (401517/166375 : ℝ) * x0^3 +
    (1502757/166375 : ℝ) * x0^2 * x1 +
    (192924/166375 : ℝ) * x0^2 * x2 +
    (812397/332750 : ℝ) * x0^2 * x3 +
    (2003524/166375 : ℝ) * x0 * x1^2 +
    (3464111/166375 : ℝ) * x0 * x1 * x2 +
    (5223483/332750 : ℝ) * x0 * x1 * x3 +
    (-3188249/166375 : ℝ) * x0 * x2^2 +
    (4054128/166375 : ℝ) * x0 * x2 * x3 +
    (1015567/332750 : ℝ) * x0 * x3^2 +
    (709031/166375 : ℝ) * x1^3 +
    (5406326/166375 : ℝ) * x1^2 * x2 +
    (3244764/166375 : ℝ) * x1^2 * x3 +
    (10742307/166375 : ℝ) * x1 * x2^2 +
    (13680471/166375 : ℝ) * x1 * x2 * x3 +
    (2822969/332750 : ℝ) * x1 * x3^2 +
    (4866058/166375 : ℝ) * x2^3 +
    (13776886/166375 : ℝ) * x2^2 * x3 +
    (2968829/166375 : ℝ) * x2 * x3^2 +
    (170352/166375 : ℝ) * x3^3

def gRootL (x0 x1 x2 x3 : ℝ) :=
    (-254908/166375 : ℝ) * x0^3 +
    (1529982/166375 : ℝ) * x0^2 * x1 +
    (894724/166375 : ℝ) * x0^2 * x2 +
    (1828797/332750 : ℝ) * x0^2 * x3 +
    (4000024/166375 : ℝ) * x0 * x1^2 +
    (8104461/166375 : ℝ) * x0 * x1 * x2 +
    (6239883/332750 : ℝ) * x0 * x1 * x3 +
    (-562549/166375 : ℝ) * x0 * x2^2 +
    (4054128/166375 : ℝ) * x0 * x2 * x3 +
    (1015567/332750 : ℝ) * x0 * x3^2 +
    (-658269/166375 : ℝ) * x1^3 +
    (-99174/166375 : ℝ) * x1^2 * x2 +
    (2228364/166375 : ℝ) * x1^2 * x3 +
    (3796907/166375 : ℝ) * x1 * x2^2 +
    (10631271/166375 : ℝ) * x1 * x2 * x3 +
    (2822969/332750 : ℝ) * x1 * x3^2 +
    (2058858/166375 : ℝ) * x2^3 +
    (11744086/166375 : ℝ) * x2^2 * x3 +
    (2968829/166375 : ℝ) * x2 * x3^2 +
    (170352/166375 : ℝ) * x3^3

def fRootLL (x0 x1 x2 x3 : ℝ) :=
    (401517/166375 : ℝ) * x0^3 +
    (1502757/166375 : ℝ) * x0^2 * x1 +
    (2602026/166375 : ℝ) * x0^2 * x2 +
    (812397/332750 : ℝ) * x0^2 * x3 +
    (2003524/166375 : ℝ) * x0 * x1^2 +
    (9475139/166375 : ℝ) * x0 * x1 * x2 +
    (5223483/332750 : ℝ) * x0 * x1 * x3 +
    (2401651/166375 : ℝ) * x0 * x2^2 +
    (5678922/166375 : ℝ) * x0 * x2 * x3 +
    (1015567/332750 : ℝ) * x0 * x3^2 +
    (709031/166375 : ℝ) * x1^3 +
    (9413374/166375 : ℝ) * x1^2 * x2 +
    (3244764/166375 : ℝ) * x1^2 * x3 +
    (23681557/166375 : ℝ) * x1 * x2^2 +
    (18903954/166375 : ℝ) * x1 * x2 * x3 +
    (2822969/332750 : ℝ) * x1 * x3^2 +
    (2473392/166375 : ℝ) * x2^3 +
    (23509936/166375 : ℝ) * x2^2 * x3 +
    (3984396/166375 : ℝ) * x2 * x3^2 +
    (170352/166375 : ℝ) * x3^3

def gRootLL (x0 x1 x2 x3 : ℝ) :=
    (-254908/166375 : ℝ) * x0^3 +
    (1529982/166375 : ℝ) * x0^2 * x1 +
    (-634724/166375 : ℝ) * x0^2 * x2 +
    (1828797/332750 : ℝ) * x0^2 * x3 +
    (4000024/166375 : ℝ) * x0 * x1^2 +
    (14224389/166375 : ℝ) * x0 * x1 * x2 +
    (6239883/332750 : ℝ) * x0 * x1 * x3 +
    (-42549/166375 : ℝ) * x0 * x2^2 +
    (7711722/166375 : ℝ) * x0 * x2 * x3 +
    (1015567/332750 : ℝ) * x0 * x3^2 +
    (-658269/166375 : ℝ) * x1^3 +
    (7900874/166375 : ℝ) * x1^2 * x2 +
    (2228364/166375 : ℝ) * x1^2 * x3 +
    (26125757/166375 : ℝ) * x1 * x2^2 +
    (16871154/166375 : ℝ) * x1 * x2 * x3 +
    (2822969/332750 : ℝ) * x1 * x3^2 +
    (2473392/166375 : ℝ) * x2^3 +
    (23509936/166375 : ℝ) * x2^2 * x3 +
    (3984396/166375 : ℝ) * x2 * x3^2 +
    (170352/166375 : ℝ) * x3^3

theorem checkRootLL (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fRootLL x0 x1 x2 x3 ∨ 0 ≤ gRootLL x0 x1 x2 x3 := by
  left
  unfold fRootLL
  positivity

def fRootLR (x0 x1 x2 x3 : ℝ) :=
    (2473392/166375 : ℝ) * x0^3 +
    (23681557/166375 : ℝ) * x0^2 * x1 +
    (2616874/166375 : ℝ) * x0^2 * x2 +
    (23509936/166375 : ℝ) * x0^2 * x3 +
    (9413374/166375 : ℝ) * x0 * x1^2 +
    (28412836/166375 : ℝ) * x0 * x1 * x2 +
    (18903954/166375 : ℝ) * x0 * x1 * x3 +
    (8221676/166375 : ℝ) * x0 * x2^2 +
    (35662028/166375 : ℝ) * x0 * x2 * x3 +
    (3984396/166375 : ℝ) * x0 * x3^2 +
    (709031/166375 : ℝ) * x1^3 +
    (5406326/166375 : ℝ) * x1^2 * x2 +
    (3244764/166375 : ℝ) * x1^2 * x3 +
    (10742307/166375 : ℝ) * x1 * x2^2 +
    (13680471/166375 : ℝ) * x1 * x2 * x3 +
    (2822969/332750 : ℝ) * x1 * x3^2 +
    (4866058/166375 : ℝ) * x2^3 +
    (13776886/166375 : ℝ) * x2^2 * x3 +
    (2968829/166375 : ℝ) * x2 * x3^2 +
    (170352/166375 : ℝ) * x3^3

def gRootLR (x0 x1 x2 x3 : ℝ) :=
    (2473392/166375 : ℝ) * x0^3 +
    (26125757/166375 : ℝ) * x0^2 * x1 +
    (7505274/166375 : ℝ) * x0^2 * x2 +
    (23509936/166375 : ℝ) * x0^2 * x3 +
    (7900874/166375 : ℝ) * x0 * x1^2 +
    (23802736/166375 : ℝ) * x0 * x1 * x2 +
    (16871154/166375 : ℝ) * x0 * x1 * x3 +
    (5051476/166375 : ℝ) * x0 * x2^2 +
    (31596428/166375 : ℝ) * x0 * x2 * x3 +
    (3984396/166375 : ℝ) * x0 * x3^2 +
    (-658269/166375 : ℝ) * x1^3 +
    (-99174/166375 : ℝ) * x1^2 * x2 +
    (2228364/166375 : ℝ) * x1^2 * x3 +
    (3796907/166375 : ℝ) * x1 * x2^2 +
    (10631271/166375 : ℝ) * x1 * x2 * x3 +
    (2822969/332750 : ℝ) * x1 * x3^2 +
    (2058858/166375 : ℝ) * x2^3 +
    (11744086/166375 : ℝ) * x2^2 * x3 +
    (2968829/166375 : ℝ) * x2 * x3^2 +
    (170352/166375 : ℝ) * x3^3

theorem checkRootLR (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fRootLR x0 x1 x2 x3 ∨ 0 ≤ gRootLR x0 x1 x2 x3 := by
  left
  unfold fRootLR
  positivity

theorem checkRootL (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fRootL x0 x1 x2 x3 ∨ 0 ≤ gRootL x0 x1 x2 x3 := by
  rcases le_total (2*x2) (1*x0) with cut | cut
  · have feq : fRootL x0 x1 x2 x3 = fRootLL (x0-2*(x2/1)) x1 (x2/1) x3 := by
      unfold fRootL fRootLL
      ring
    have geq : gRootL x0 x1 x2 x3 = gRootLL (x0-2*(x2/1)) x1 (x2/1) x3 := by
      unfold gRootL gRootLL
      ring
    rw [feq, geq]
    apply checkRootLL <;> linarith
  · have feq : fRootL x0 x1 x2 x3 = fRootLR (x0/2) x1 (x2-1*(x0/2)) x3 := by
      unfold fRootL fRootLR
      ring
    have geq : gRootL x0 x1 x2 x3 = gRootLR (x0/2) x1 (x2-1*(x0/2)) x3 := by
      unfold gRootL gRootLR
      ring
    rw [feq, geq]
    apply checkRootLR <;> linarith

def fRootR (x0 x1 x2 x3 : ℝ) :=
    (4866058/166375 : ℝ) * x0^3 +
    (10742307/166375 : ℝ) * x0^2 * x1 +
    (20974672/166375 : ℝ) * x0^2 * x2 +
    (13776886/166375 : ℝ) * x0^2 * x3 +
    (5406326/166375 : ℝ) * x0 * x1^2 +
    (14556392/166375 : ℝ) * x0 * x1 * x2 +
    (13680471/166375 : ℝ) * x0 * x1 * x3 +
    (28122866/166375 : ℝ) * x0 * x2^2 +
    (19445516/166375 : ℝ) * x0 * x2 * x3 +
    (2968829/166375 : ℝ) * x0 * x3^2 +
    (709031/166375 : ℝ) * x1^3 +
    (1399278/166375 : ℝ) * x1^2 * x2 +
    (3244764/166375 : ℝ) * x1^2 * x3 +
    (9825113/166375 : ℝ) * x1 * x2^2 +
    (8456988/166375 : ℝ) * x1 * x2 * x3 +
    (2822969/332750 : ℝ) * x1 * x3^2 +
    (8802116/166375 : ℝ) * x2^3 +
    (7293424/166375 : ℝ) * x2^2 * x3 +
    (1953262/166375 : ℝ) * x2 * x3^2 +
    (170352/166375 : ℝ) * x3^3

def gRootR (x0 x1 x2 x3 : ℝ) :=
    (2058858/166375 : ℝ) * x0^3 +
    (3796907/166375 : ℝ) * x0^2 * x1 +
    (7301672/166375 : ℝ) * x0^2 * x2 +
    (11744086/166375 : ℝ) * x0^2 * x3 +
    (-99174/166375 : ℝ) * x0 * x1^2 +
    (-8615108/166375 : ℝ) * x0 * x1 * x2 +
    (10631271/166375 : ℝ) * x0 * x1 * x3 +
    (12005666/166375 : ℝ) * x0 * x2^2 +
    (15379916/166375 : ℝ) * x0 * x2 * x3 +
    (2968829/166375 : ℝ) * x0 * x3^2 +
    (-658269/166375 : ℝ) * x1^3 +
    (-8099222/166375 : ℝ) * x1^2 * x2 +
    (2228364/166375 : ℝ) * x1^2 * x3 +
    (-6292087/166375 : ℝ) * x1 * x2^2 +
    (4391388/166375 : ℝ) * x1 * x2 * x3 +
    (2822969/332750 : ℝ) * x1 * x3^2 +
    (8802116/166375 : ℝ) * x2^3 +
    (7293424/166375 : ℝ) * x2^2 * x3 +
    (1953262/166375 : ℝ) * x2 * x3^2 +
    (170352/166375 : ℝ) * x3^3

theorem checkRootR (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fRootR x0 x1 x2 x3 ∨ 0 ≤ gRootR x0 x1 x2 x3 := by
  left
  unfold fRootR
  positivity

theorem checkRoot (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fRoot x0 x1 x2 x3 ∨ 0 ≤ gRoot x0 x1 x2 x3 := by
  rcases le_total (2*x2) (1*x0) with cut | cut
  · have feq : fRoot x0 x1 x2 x3 = fRootL (x0-2*(x2/1)) x1 (x2/1) x3 := by
      unfold fRoot fRootL
      ring
    have geq : gRoot x0 x1 x2 x3 = gRootL (x0-2*(x2/1)) x1 (x2/1) x3 := by
      unfold gRoot gRootL
      ring
    rw [feq, geq]
    apply checkRootL <;> linarith
  · have feq : fRoot x0 x1 x2 x3 = fRootR (x0/2) x1 (x2-1*(x0/2)) x3 := by
      unfold fRoot fRootR
      ring
    have geq : gRoot x0 x1 x2 x3 = gRootR (x0/2) x1 (x2-1*(x0/2)) x3 := by
      unfold gRoot gRootR
      ring
    rw [feq, geq]
    apply checkRootR <;> linarith

theorem lower : Ratio.Holds (103 : ℝ) := by
  intro x0 x1 x2 e h0 h1 h2 he hf hg
  by_contra! bad
  let r := (103 : ℝ)*e-((48 : ℝ)*e+((1 : ℝ)*x0 + (2 : ℝ)*x1 + (2 : ℝ)*x2))
  have hr : 0 ≤ r := by unfold r; linarith
  have ok := checkRoot x0 x1 x2 r h0 h1 h2 hr
  have feq : fRoot x0 x1 x2 r = PlaneLimit.cubic x0 x1 x2 e := by
    unfold fRoot r PlaneLimit.cubic
    ring
  have geq : gRoot x0 x1 x2 r = Ratio.secondCost x0 x1 x2 e := by
    unfold gRoot r Ratio.secondCost
    unfold PlaneLimit.cubic
    ring
  rw [feq,geq] at ok
  exact ok.elim (not_le.mpr hf) (not_le.mpr hg)

theorem physical : ∀ (v : ScaleOrbit.Point) (a c : ℝ), LeadingFields.Periods v →
    0 ≤ c → 0 < Ceiling.energy v a c →
    (LeadingFields.Minimum (OddLattice.grid a) c v → (103 : ℝ)*Ceiling.energy v a c < Ceiling.casimir v a c) ∧
    (v.b=0 → LeadingFields.Slice (OddLattice.grid a) c v → (103 : ℝ)*Ceiling.energy v a c < Ceiling.casimir v a c) := by
  intro v a c hp hc he
  exact ⟨fun h => Ratio.fromSign lower hp hc h he,
    fun b h => Ratio.fromSlice lower hp hc b h he⟩

theorem constraints :
    (Ratio.Holds (103 : ℝ)) ∧
    (∀ (v : ScaleOrbit.Point) (a c : ℝ), LeadingFields.Periods v →
    0 ≤ c → 0 < Ceiling.energy v a c →
    (LeadingFields.Minimum (OddLattice.grid a) c v → (103 : ℝ)*Ceiling.energy v a c < Ceiling.casimir v a c) ∧
    (v.b=0 → LeadingFields.Slice (OddLattice.grid a) c v → (103 : ℝ)*Ceiling.energy v a c < Ceiling.casimir v a c)) :=
  ⟨lower, physical⟩

end Generated

#print axioms Generated.constraints
#print axioms PlaneContraction.square
#print axioms PlaneContraction.derivs
#print axioms PlaneContraction.volEq
#print axioms PlaneContraction.blockEq
#print axioms PlaneContraction.periods
#print axioms PlaneContraction.compareBlock
#print axioms PlaneContraction.sumBound
#print axioms PlaneContraction.commute
#print axioms PlaneContraction.energy
#print axioms PlaneContraction.shiftEnergy
#print axioms PlaneContraction.majorant
#print axioms PlaneContraction.zero
#print axioms PlaneContraction.derivative
#print axioms PlaneContraction.tangent
#print axioms PlaneContraction.complete
#print axioms PlaneContraction.discriminant
#print axioms PlaneContraction.matrix
#print axioms PlaneContraction.identity
#print axioms PlaneContraction.restriction
#print axioms PlaneContraction.sum_eq
#print axioms PlaneContraction.small
#print axioms PlaneContraction.coupled
#print axioms PlaneContraction.variation
#print axioms PlaneContraction.compare
#print axioms PlaneContraction.stress
#print axioms PlaneContraction.secondBound
#print axioms PlaneContraction.strict
#print axioms PlaneContraction.paired
#print axioms PlaneContraction.sliceState
#print axioms PlaneLimit.condition
#print axioms PlaneLimit.result
#print axioms PlaneLimit.restricted
#print axioms PlaneLimit.fromSlice
#print axioms PlaneLimit.fromSign
#print axioms Ratio.lower
#print axioms Ratio.both
#print axioms Ratio.reduced
#print axioms Ratio.fromSlice
#print axioms Ratio.fromSign
#print axioms Ratio.monotone
#print axioms Ratio.pathOutside
