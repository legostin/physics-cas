-- General transfer lemmas and representative scalar checks. The observations,
-- construction of the domain, full tree and matrix tests are external.
import PhysicsCAS.Predict

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  2*(10827829/1419000 : ℝ) = (923/20 : ℝ)*(124/5 : ℝ)*(10827829/812036940 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  norm_num

def claim1 : Prop :=
  ∀ s t : ℝ, 1/(9750 : ℝ) ≤ s → (74178624839926949506821128686935486064957580073036120482859269438400087130856943244369/2235027904746712221183946600834644665524210935738616556450929500000000000000000000000 : ℝ)*s ≤ t → s*t ≤ (4882020202239174984237817165350200663868283070061284548218750000000000000000000000000000000000000/1721651600741314021279784386081527517358889281390135652201556615660426719249594152268107557760584209989 : ℝ) → (1/9750 : ℝ) ≤ s ∧ s ≤ (1/3250 : ℝ) ∧ (11/3250 : ℝ) ≤ t ∧ t ≤ (9/325 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  intro s t a b c
  have d := MixingLaw.box (T := (9750 : ℝ)) (by norm_num) a (by norm_num) b c
  have f : (74178624839926949506821128686935486064957580073036120482859269438400087130856943244369/2235027904746712221183946600834644665524210935738616556450929500000000000000000000000 : ℝ)*s^2 ≤ (74178624839926949506821128686935486064957580073036120482859269438400087130856943244369/2235027904746712221183946600834644665524210935738616556450929500000000000000000000000 : ℝ)*(1/3250 : ℝ)^2 := d.2.2.1.trans (by norm_num)
  exact ⟨le_trans (by norm_num) a, le_of_sq_le_sq (le_of_mul_le_mul_left f (by norm_num)) (by norm_num),
    le_trans (by norm_num) d.1, d.2.1.trans (by norm_num)⟩

def claim2 : Prop :=
  (14678957137707116368677408219367913030103055584877185147800042221539532148309675376603609049/18284898864409180468644980392593510424929393696936804450000000000000000000000000000000000000000 : ℝ) ≤ (110094888281644538051874664757721227092167060071854197/137139156911745855712890625000000000000000000000000000000 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  norm_num

def claim3 : Prop :=
  (-23741084403341/200000000000 : ℝ) ≤ (-237407021970569/2000000000000 : ℝ) ∧ (-237407021970569/2000000000000 : ℝ) ≤ (-14837699994233/125000000000 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  norm_num

def claim4 : Prop :=
  (1399754411743991303649491042817349831/3603195800390729800297000000000000 : ℝ) ≤ (1399761507425693203294533316766684053/3603195800390729800297000000000000 : ℝ) ∧ (1399761507425693203294533316766684053/3603195800390729800297000000000000 : ℝ) ≤ (55990744124295804117583023628640731/144127832015629192011880000000000 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  norm_num

theorem constraints : ((claim0 ∧ claim1) ∧ (claim2 ∧ (claim3 ∧ claim4))) :=
  ⟨⟨check0, check1⟩, ⟨check2, ⟨check3, check4⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms PredictLaw.change
#print axioms PredictLaw.observed
#print axioms PredictLaw.midpoint
#print axioms PredictLaw.bisect
#print axioms PredictLaw.offsets
#print axioms PredictLaw.contrast
#print axioms PredictLaw.bracket
#print axioms PredictLaw.triangle
#print axioms PredictLaw.cover
#print axioms PredictLaw.affine
#print axioms MixingLaw.schur
#print axioms MixingLaw.chord
#print axioms MixingLaw.endpoint
#print axioms MixingLaw.speed
#print axioms MixingLaw.velocity
#print axioms MixingLaw.product
#print axioms MixingLaw.box
#print axioms MixingLaw.absorb
#print axioms MixingLaw.separate
