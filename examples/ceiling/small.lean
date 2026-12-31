-- Full orthant, including boundary faces. Strict signs exclude the origin.
import PhysicsCAS.Ceiling

noncomputable section
namespace Generated
set_option maxHeartbeats 9000000
set_option maxRecDepth 12000
set_option linter.unusedVariables false

def fRoot (x0 x1 x2 x3 : ℝ) :=
    (24515/4608 : ℝ) * x0^3 +
    (9335/512 : ℝ) * x0^2 * x1 +
    (-3365/384 : ℝ) * x0^2 * x2 +
    (1885/288 : ℝ) * x0^2 * x3 +
    (3605/192 : ℝ) * x0 * x1^2 +
    (-3319/128 : ℝ) * x0 * x1 * x2 +
    (55541/2304 : ℝ) * x0 * x1 * x3 +
    (-7703/384 : ℝ) * x0 * x2^2 +
    (18289/1152 : ℝ) * x0 * x2 * x3 +
    (23111/4608 : ℝ) * x0 * x3^2 +
    (4819/1152 : ℝ) * x1^3 +
    (-1811/192 : ℝ) * x1^2 * x2 +
    (28477/1152 : ℝ) * x1^2 * x3 +
    (8785/384 : ℝ) * x1 * x2^2 +
    (62759/1152 : ℝ) * x1 * x2 * x3 +
    (54811/4608 : ℝ) * x1 * x3^2 +
    (5399/144 : ℝ) * x2^3 +
    (25577/576 : ℝ) * x2^2 * x3 +
    (2147/144 : ℝ) * x2 * x3^2 +
    (1183/768 : ℝ) * x3^3

def fRootL (x0 x1 x2 x3 : ℝ) :=
    (24515/4608 : ℝ) * x0^3 +
    (9335/512 : ℝ) * x0^2 * x1 +
    (3685/512 : ℝ) * x0^2 * x2 +
    (1885/288 : ℝ) * x0^2 * x3 +
    (3605/192 : ℝ) * x0 * x1^2 +
    (2697/256 : ℝ) * x0 * x1 * x2 +
    (55541/2304 : ℝ) * x0 * x1 * x3 +
    (-33217/1536 : ℝ) * x0 * x2^2 +
    (11123/384 : ℝ) * x0 * x2 * x3 +
    (23111/4608 : ℝ) * x0 * x3^2 +
    (4819/1152 : ℝ) * x1^3 +
    (299/32 : ℝ) * x1^2 * x2 +
    (28477/1152 : ℝ) * x1^2 * x3 +
    (23317/1536 : ℝ) * x1 * x2^2 +
    (60353/768 : ℝ) * x1 * x2 * x3 +
    (54811/4608 : ℝ) * x1 * x3^2 +
    (7163/512 : ℝ) * x2^3 +
    (25661/384 : ℝ) * x2^2 * x3 +
    (30605/1536 : ℝ) * x2 * x3^2 +
    (1183/768 : ℝ) * x3^3

def fRootLL (x0 x1 x2 x3 : ℝ) :=
    (24515/4608 : ℝ) * x0^3 +
    (9335/512 : ℝ) * x0^2 * x1 +
    (17785/768 : ℝ) * x0^2 * x2 +
    (1885/288 : ℝ) * x0^2 * x3 +
    (3605/192 : ℝ) * x0 * x1^2 +
    (47 : ℝ) * x0 * x1 * x2 +
    (55541/2304 : ℝ) * x0 * x1 * x3 +
    (419/48 : ℝ) * x0 * x2^2 +
    (48449/1152 : ℝ) * x0 * x2 * x3 +
    (23111/4608 : ℝ) * x0 * x3^2 +
    (4819/1152 : ℝ) * x1^3 +
    (5399/192 : ℝ) * x1^2 * x2 +
    (28477/1152 : ℝ) * x1^2 * x3 +
    (4219/96 : ℝ) * x1 * x2^2 +
    (29575/288 : ℝ) * x1 * x2 * x3 +
    (54811/4608 : ℝ) * x1 * x3^2 +
    (703/144 : ℝ) * x2^3 +
    (29473/288 : ℝ) * x2^2 * x3 +
    (57463/2304 : ℝ) * x2 * x3^2 +
    (1183/768 : ℝ) * x3^3

theorem proofRootLL (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (hn : 0 < x0+x1+x2+x3) :
    0 < fRootLL x0 x1 x2 x3 := by
  unfold fRootLL
  have nz : 0 < x0 ∨ 0 < x1 ∨ 0 < x2 ∨ 0 < x3 := by
    by_contra! h
    linarith
  have hp : 0 < (24515/4608 : ℝ) * x0^3 +
    (4819/1152 : ℝ) * x1^3 +
    (703/144 : ℝ) * x2^3 +
    (1183/768 : ℝ) * x3^3 := by
    rcases nz with h | h | h | h <;> positivity
  have hq : 0 ≤ (9335/512 : ℝ) * x0^2 * x1 +
    (17785/768 : ℝ) * x0^2 * x2 +
    (1885/288 : ℝ) * x0^2 * x3 +
    (3605/192 : ℝ) * x0 * x1^2 +
    (47 : ℝ) * x0 * x1 * x2 +
    (55541/2304 : ℝ) * x0 * x1 * x3 +
    (419/48 : ℝ) * x0 * x2^2 +
    (48449/1152 : ℝ) * x0 * x2 * x3 +
    (23111/4608 : ℝ) * x0 * x3^2 +
    (5399/192 : ℝ) * x1^2 * x2 +
    (28477/1152 : ℝ) * x1^2 * x3 +
    (4219/96 : ℝ) * x1 * x2^2 +
    (29575/288 : ℝ) * x1 * x2 * x3 +
    (54811/4608 : ℝ) * x1 * x3^2 +
    (29473/288 : ℝ) * x2^2 * x3 +
    (57463/2304 : ℝ) * x2 * x3^2 := by positivity
  convert add_pos_of_pos_of_nonneg hp hq using 1
  ring

def fRootLR (x0 x1 x2 x3 : ℝ) :=
    (703/144 : ℝ) * x0^3 +
    (4219/96 : ℝ) * x0^2 * x1 +
    (71/12 : ℝ) * x0^2 * x2 +
    (29473/288 : ℝ) * x0^2 * x3 +
    (5399/192 : ℝ) * x0 * x1^2 +
    (1963/48 : ℝ) * x0 * x1 * x2 +
    (29575/288 : ℝ) * x0 * x1 * x3 +
    (15625/768 : ℝ) * x0 * x2^2 +
    (20815/128 : ℝ) * x0 * x2 * x3 +
    (57463/2304 : ℝ) * x0 * x3^2 +
    (4819/1152 : ℝ) * x1^3 +
    (299/32 : ℝ) * x1^2 * x2 +
    (28477/1152 : ℝ) * x1^2 * x3 +
    (23317/1536 : ℝ) * x1 * x2^2 +
    (60353/768 : ℝ) * x1 * x2 * x3 +
    (54811/4608 : ℝ) * x1 * x3^2 +
    (7163/512 : ℝ) * x2^3 +
    (25661/384 : ℝ) * x2^2 * x3 +
    (30605/1536 : ℝ) * x2 * x3^2 +
    (1183/768 : ℝ) * x3^3

theorem proofRootLR (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (hn : 0 < x0+x1+x2+x3) :
    0 < fRootLR x0 x1 x2 x3 := by
  unfold fRootLR
  have nz : 0 < x0 ∨ 0 < x1 ∨ 0 < x2 ∨ 0 < x3 := by
    by_contra! h
    linarith
  have hp : 0 < (703/144 : ℝ) * x0^3 +
    (4819/1152 : ℝ) * x1^3 +
    (7163/512 : ℝ) * x2^3 +
    (1183/768 : ℝ) * x3^3 := by
    rcases nz with h | h | h | h <;> positivity
  have hq : 0 ≤ (4219/96 : ℝ) * x0^2 * x1 +
    (71/12 : ℝ) * x0^2 * x2 +
    (29473/288 : ℝ) * x0^2 * x3 +
    (5399/192 : ℝ) * x0 * x1^2 +
    (1963/48 : ℝ) * x0 * x1 * x2 +
    (29575/288 : ℝ) * x0 * x1 * x3 +
    (15625/768 : ℝ) * x0 * x2^2 +
    (20815/128 : ℝ) * x0 * x2 * x3 +
    (57463/2304 : ℝ) * x0 * x3^2 +
    (299/32 : ℝ) * x1^2 * x2 +
    (28477/1152 : ℝ) * x1^2 * x3 +
    (23317/1536 : ℝ) * x1 * x2^2 +
    (60353/768 : ℝ) * x1 * x2 * x3 +
    (54811/4608 : ℝ) * x1 * x3^2 +
    (25661/384 : ℝ) * x2^2 * x3 +
    (30605/1536 : ℝ) * x2 * x3^2 := by positivity
  convert add_pos_of_pos_of_nonneg hp hq using 1
  ring

theorem proofRootL (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (hn : 0 < x0+x1+x2+x3) :
    0 < fRootL x0 x1 x2 x3 := by
  rcases le_total (1*x2) (1*x0) with cut | cut
  · have e : fRootL x0 x1 x2 x3 = fRootLL (x0 - 1*(x2/1)) x1 (x2/1) x3 := by
      unfold fRootL fRootLL
      ring
    rw [e]
    apply proofRootLL <;> linarith
  · have e : fRootL x0 x1 x2 x3 = fRootLR (x0/1) x1 (x2 - 1*(x0/1)) x3 := by
      unfold fRootL fRootLR
      ring
    rw [e]
    apply proofRootLR <;> linarith

def fRootR (x0 x1 x2 x3 : ℝ) :=
    (7163/512 : ℝ) * x0^3 +
    (23317/1536 : ℝ) * x0^2 * x1 +
    (24421/384 : ℝ) * x0^2 * x2 +
    (25661/384 : ℝ) * x0^2 * x3 +
    (299/32 : ℝ) * x0 * x1^2 +
    (7613/384 : ℝ) * x0 * x1 * x2 +
    (60353/768 : ℝ) * x0 * x1 * x3 +
    (35489/384 : ℝ) * x0 * x2^2 +
    (40199/384 : ℝ) * x0 * x2 * x3 +
    (30605/1536 : ℝ) * x0 * x3^2 +
    (4819/1152 : ℝ) * x1^3 +
    (-1811/192 : ℝ) * x1^2 * x2 +
    (28477/1152 : ℝ) * x1^2 * x3 +
    (8785/384 : ℝ) * x1 * x2^2 +
    (62759/1152 : ℝ) * x1 * x2 * x3 +
    (54811/4608 : ℝ) * x1 * x3^2 +
    (5399/144 : ℝ) * x2^3 +
    (25577/576 : ℝ) * x2^2 * x3 +
    (2147/144 : ℝ) * x2 * x3^2 +
    (1183/768 : ℝ) * x3^3

def fRootRL (x0 x1 x2 x3 : ℝ) :=
    (7163/512 : ℝ) * x0^3 +
    (23317/1536 : ℝ) * x0^2 * x1 +
    (121001/1536 : ℝ) * x0^2 * x2 +
    (25661/384 : ℝ) * x0^2 * x3 +
    (299/32 : ℝ) * x0 * x1^2 +
    (14789/384 : ℝ) * x0 * x1 * x2 +
    (60353/768 : ℝ) * x0 * x1 * x3 +
    (23345/192 : ℝ) * x0 * x2^2 +
    (46917/256 : ℝ) * x0 * x2 * x3 +
    (30605/1536 : ℝ) * x0 * x3^2 +
    (4819/1152 : ℝ) * x1^3 +
    (399/128 : ℝ) * x1^2 * x2 +
    (28477/1152 : ℝ) * x1^2 * x3 +
    (265/16 : ℝ) * x1 * x2^2 +
    (119713/1152 : ℝ) * x1 * x2 * x3 +
    (54811/4608 : ℝ) * x1 * x3^2 +
    (15875/288 : ℝ) * x2^3 +
    (71195/576 : ℝ) * x2^2 * x3 +
    (123515/4608 : ℝ) * x2 * x3^2 +
    (1183/768 : ℝ) * x3^3

theorem proofRootRL (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (hn : 0 < x0+x1+x2+x3) :
    0 < fRootRL x0 x1 x2 x3 := by
  unfold fRootRL
  have nz : 0 < x0 ∨ 0 < x1 ∨ 0 < x2 ∨ 0 < x3 := by
    by_contra! h
    linarith
  have hp : 0 < (7163/512 : ℝ) * x0^3 +
    (4819/1152 : ℝ) * x1^3 +
    (15875/288 : ℝ) * x2^3 +
    (1183/768 : ℝ) * x3^3 := by
    rcases nz with h | h | h | h <;> positivity
  have hq : 0 ≤ (23317/1536 : ℝ) * x0^2 * x1 +
    (121001/1536 : ℝ) * x0^2 * x2 +
    (25661/384 : ℝ) * x0^2 * x3 +
    (299/32 : ℝ) * x0 * x1^2 +
    (14789/384 : ℝ) * x0 * x1 * x2 +
    (60353/768 : ℝ) * x0 * x1 * x3 +
    (23345/192 : ℝ) * x0 * x2^2 +
    (46917/256 : ℝ) * x0 * x2 * x3 +
    (30605/1536 : ℝ) * x0 * x3^2 +
    (399/128 : ℝ) * x1^2 * x2 +
    (28477/1152 : ℝ) * x1^2 * x3 +
    (265/16 : ℝ) * x1 * x2^2 +
    (119713/1152 : ℝ) * x1 * x2 * x3 +
    (54811/4608 : ℝ) * x1 * x3^2 +
    (71195/576 : ℝ) * x2^2 * x3 +
    (123515/4608 : ℝ) * x2 * x3^2 := by positivity
  convert add_pos_of_pos_of_nonneg hp hq using 1
  ring

def fRootRR (x0 x1 x2 x3 : ℝ) :=
    (7163/512 : ℝ) * x0^3 +
    (121001/1536 : ℝ) * x0^2 * x1 +
    (24421/384 : ℝ) * x0^2 * x2 +
    (25661/384 : ℝ) * x0^2 * x3 +
    (23345/192 : ℝ) * x0 * x1^2 +
    (26197/128 : ℝ) * x0 * x1 * x2 +
    (46917/256 : ℝ) * x0 * x1 * x3 +
    (35489/384 : ℝ) * x0 * x2^2 +
    (40199/384 : ℝ) * x0 * x2 * x3 +
    (30605/1536 : ℝ) * x0 * x3^2 +
    (15875/288 : ℝ) * x1^3 +
    (14285/96 : ℝ) * x1^2 * x2 +
    (71195/576 : ℝ) * x1^2 * x3 +
    (51977/384 : ℝ) * x1 * x2^2 +
    (165067/1152 : ℝ) * x1 * x2 * x3 +
    (123515/4608 : ℝ) * x1 * x3^2 +
    (5399/144 : ℝ) * x2^3 +
    (25577/576 : ℝ) * x2^2 * x3 +
    (2147/144 : ℝ) * x2 * x3^2 +
    (1183/768 : ℝ) * x3^3

theorem proofRootRR (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (hn : 0 < x0+x1+x2+x3) :
    0 < fRootRR x0 x1 x2 x3 := by
  unfold fRootRR
  have nz : 0 < x0 ∨ 0 < x1 ∨ 0 < x2 ∨ 0 < x3 := by
    by_contra! h
    linarith
  have hp : 0 < (7163/512 : ℝ) * x0^3 +
    (15875/288 : ℝ) * x1^3 +
    (5399/144 : ℝ) * x2^3 +
    (1183/768 : ℝ) * x3^3 := by
    rcases nz with h | h | h | h <;> positivity
  have hq : 0 ≤ (121001/1536 : ℝ) * x0^2 * x1 +
    (24421/384 : ℝ) * x0^2 * x2 +
    (25661/384 : ℝ) * x0^2 * x3 +
    (23345/192 : ℝ) * x0 * x1^2 +
    (26197/128 : ℝ) * x0 * x1 * x2 +
    (46917/256 : ℝ) * x0 * x1 * x3 +
    (35489/384 : ℝ) * x0 * x2^2 +
    (40199/384 : ℝ) * x0 * x2 * x3 +
    (30605/1536 : ℝ) * x0 * x3^2 +
    (14285/96 : ℝ) * x1^2 * x2 +
    (71195/576 : ℝ) * x1^2 * x3 +
    (51977/384 : ℝ) * x1 * x2^2 +
    (165067/1152 : ℝ) * x1 * x2 * x3 +
    (123515/4608 : ℝ) * x1 * x3^2 +
    (25577/576 : ℝ) * x2^2 * x3 +
    (2147/144 : ℝ) * x2 * x3^2 := by positivity
  convert add_pos_of_pos_of_nonneg hp hq using 1
  ring

theorem proofRootR (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (hn : 0 < x0+x1+x2+x3) :
    0 < fRootR x0 x1 x2 x3 := by
  rcases le_total (1*x2) (1*x1) with cut | cut
  · have e : fRootR x0 x1 x2 x3 = fRootRL x0 (x1 - 1*(x2/1)) (x2/1) x3 := by
      unfold fRootR fRootRL
      ring
    rw [e]
    apply proofRootRL <;> linarith
  · have e : fRootR x0 x1 x2 x3 = fRootRR x0 (x1/1) (x2 - 1*(x1/1)) x3 := by
      unfold fRootR fRootRR
      ring
    rw [e]
    apply proofRootRR <;> linarith

theorem proofRoot (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) (hn : 0 < x0+x1+x2+x3) :
    0 < fRoot x0 x1 x2 x3 := by
  rcases le_total (1*x2) (1*x0) with cut | cut
  · have e : fRoot x0 x1 x2 x3 = fRootL (x0 - 1*(x2/1)) x1 (x2/1) x3 := by
      unfold fRoot fRootL
      ring
    rw [e]
    apply proofRootL <;> linarith
  · have e : fRoot x0 x1 x2 x3 = fRootR (x0/1) x1 (x2 - 1*(x0/1)) x3 := by
      unfold fRoot fRootR
      ring
    rw [e]
    apply proofRootR <;> linarith

theorem sign : EnergyLimit.Positive (96 : ℝ) := by
  intro x0 x1 x2 x3 h0 h1 h2 h3 hn
  have e : EnergyLimit.form (96 : ℝ) x0 x1 x2 x3 = fRoot x0 x1 x2 x3 := by
    unfold EnergyLimit.form fRoot
    ring
  rw [e]
  exact proofRoot x0 x1 x2 x3 h0 h1 h2 h3 hn

theorem constraints {v : ScaleOrbit.Point} {a c : ℝ} (h : LeadingFields.Periods v)
    (hc : 0 ≤ c) (he : 0 < Ceiling.energy v a c) :
    (LeadingFields.Minimum (OddLattice.grid a) c v →
        (96 : ℝ)*Ceiling.energy v a c < Ceiling.casimir v a c) ∧
    (v.b = 0 → LeadingFields.Slice (OddLattice.grid a) c v →
        (96 : ℝ)*Ceiling.energy v a c < Ceiling.casimir v a c) :=
  ⟨fun hm => Ceiling.fromSign (by norm_num) sign h hc hm he,
    fun hb hm => Ceiling.fromSlice (by norm_num) sign h hc hb hm he⟩

end Generated

#print axioms Generated.constraints
#print axioms ScaleCurvature.derivative
#print axioms ScaleCurvature.profileEq
#print axioms ScaleCurvature.mixed
#print axioms ScaleCurvature.identities
#print axioms ScaleCurvature.direction
#print axioms ScaleCurvature.restriction
#print axioms WindingTrial.sandwich
#print axioms WindingTrial.compare
#print axioms WindingTrial.comparison
#print axioms WindingTrial.majorant
#print axioms WindingTrial.slopeUpper
#print axioms WindingTrial.pressure
#print axioms WindingTrial.both
#print axioms WindingTrial.bound
#print axioms WindingTrial.commute
#print axioms WindingTrial.volume
#print axioms WindingTrial.moved
#print axioms WindingTrial.toState
#print axioms WindingTrial.regular
#print axioms CeilingBudget.restrictGap
#print axioms CeilingBudget.limit
#print axioms CeilingBudget.cubic
#print axioms EnergyLimit.reduce
#print axioms EnergyLimit.reduced
#print axioms EnergyLimit.sufficient
#print axioms EnergyLimit.boundAt
#print axioms LeadingFields.vol
#print axioms LeadingFields.value
#print axioms LeadingFields.pull
#print axioms LeadingFields.shearTest
#print axioms LeadingFields.scales
#print axioms LeadingFields.orbital
#print axioms LeadingFields.well
#print axioms LeadingFields.winding
#print axioms LeadingFields.limit
#print axioms LeadingFields.sliceLimit
#print axioms OddLattice.least
#print axioms OddLattice.nz
#print axioms OddLattice.one
#print axioms OddLattice.five
#print axioms OddLattice.coordinate
#print axioms OddLattice.fibre
#print axioms OddLattice.linear
#print axioms OddLattice.converges
#print axioms Ceiling.fromSign
#print axioms Ceiling.frontier
#print axioms Ceiling.fromSlice
#print axioms Ceiling.ten
#print axioms Ceiling.descend
#print axioms Ceiling.obstruction
