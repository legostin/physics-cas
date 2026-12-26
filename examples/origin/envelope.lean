-- Charge envelope over a common ten percent change in the nuclear Coulomb term.
-- The nuclear table itself is an external input.
import PhysicsCAS.Origin

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ t : ℝ, -0.1 ≤ t → t ≤ 0.1 → 0.91 ≤ |1 - ((2198816235907278466689665407529941643520000/27061704132854642468441891982570427778302879 : ℝ)+t*(-277430607441513616417291413218640640000/892144092291911290168414021403420695988007 : ℝ))|

private theorem check0 : claim0 := by
  unfold claim0
  intro t lo hi
  apply le_trans _ (le_abs_self _)
  linarith

def claim1 : Prop :=
  |(22848978073204770155421811694732805760000/11597873199794846772189382278244469047844091 : ℝ)| ≤ 0.002

private theorem check1 : claim1 := by
  unfold claim1
  norm_num

def claim2 : Prop :=
  ∀ t : ℝ, -0.1 ≤ t → t ≤ 0.1 → 0.0027 ≤ |((-67733727107630613626972007849189242853551754963615573469410956849359535750/24307726200912701911217945070771951156807241828948256592132289957890481370097 : ℝ)+t*(9826463601945769370679398388541794408254748325720748056209550/27291630762683276599683543761962950088436387184849677143120127221 : ℝ))|

private theorem check2 : claim2 := by
  unfold claim2
  intro t lo hi
  apply le_trans _ (neg_le_abs _)
  linarith

def claim3 : Prop :=
  |(-1213771947408262912292547786635933315371098654204824958510508075/627707507541715361792721506525147852034036905251542574291762926083 : ℝ)| ≤ 0.002

private theorem check3 : claim3 := by
  unfold claim3
  norm_num

def claim4 : Prop :=
  ∀ t : ℝ, -0.1 ≤ t → t ≤ 0.1 → |1 - ((2049075546705458303785004805653601125320446835018343352989491983963388629035/24307726200912701911217945070771951156807241828948256592132289957890481370097 : ℝ)+t*(-14897491443577041862816326146930364052253746457957066750730895/27291630762683276599683543761962950088436387184849677143120127221 : ℝ))| ≤ 1

private theorem check4 : claim4 := by
  unfold claim4
  intro t lo hi
  rw [abs_le]
  constructor <;> linarith

def claim5 : Prop :=
  |(4037865673932211867618863166237247859125391108702520904334916435/1255415015083430723585443013050295704068073810503085148583525852166 : ℝ)| ≤ 0.004

private theorem check5 : claim5 := by
  unfold claim5
  norm_num

theorem constraints : ((claim0 ∧ (claim1 ∧ claim2)) ∧ (claim3 ∧ (claim4 ∧ claim5))) :=
  ⟨⟨check0, ⟨check1, check2⟩⟩, ⟨check3, ⟨check4, check5⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms OriginLaw.kinetic
#print axioms OriginLaw.ratio
#print axioms OriginLaw.band
#print axioms OriginLaw.monotone
#print axioms OriginLaw.gap
#print axioms OriginLaw.envelope
#print axioms OriginLaw.obstruction
#print axioms OriginLaw.common
#print axioms OriginLaw.full
#print axioms OriginLaw.suppressed
