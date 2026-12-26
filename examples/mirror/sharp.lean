-- Exact arithmetic and the stated response model. Physical inputs are external.
import PhysicsCAS.Mirror

namespace Generated
set_option maxHeartbeats 6000000
set_option linter.unusedVariables false

def claim0 : Prop :=
  MirrorLaw.Table (397748309770313805672638090350695920552521137652918476954573240431435200/58940983808385950894361206392789221366244744983725112195827885123079079017 : ℝ) (74586139072314374231347282373261168774524637/81185112398563927405325675947711283334908637 : ℝ) (74591188309369809779166077076981748034172637/81185112398563927405325675947711283334908637 : ℝ) (22848978073204770155421811694732805760000/11597873199794846772189382278244469047844091 : ℝ) (18651793997246664143949310510/2002020115211978146591916347407 : ℝ) (275487844869558297506203870/29880897241969823083461438021 : ℝ) (5746061439068936207578650/2159676499689296814015012241 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  intro d v h reg
  have cases : (d = 5 ∧ v = -2 ∧ h = 7) ∨ (d = 5 ∧ v = -1 ∧ h = 8) ∨
      (d = 5 ∧ v = 0 ∧ h = 9) ∨ (d = 5 ∧ v = 1 ∧ h = 10) ∨
      (d = 5 ∧ v = 2 ∧ h = 11) ∨ (d = 10 ∧ v = -3 ∧ h = 12) := by
    unfold MirrorLaw.Case at reg
    omega
  rcases cases with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    norm_num [MirrorLaw.Edge, MirrorLaw.Supports]

def claim1 : Prop :=
  ∀ (i j k : Fin 3) (c₁ c₂ c₃ y₁ y₂ y₃ l₁ l₂ l₃ : Fin 4),
   MirrorLaw.exponent i j k c₁ c₂ c₃ ≠ 0 →
   ∀ K w x n z : ℝ, 5 ≤ K → 0 ≤ w → w ≤ 1 → 0 ≤ x → x ≤ 1 →
   0 < n → n ≤ 3 → 0 ≤ z →
   let D := K * MirrorLaw.exponent i j k c₁ c₂ c₃
   let u := MirrorLaw.mix w (MirrorLaw.exponent i j k y₁ y₂ y₃) (MirrorLaw.exponent i j k l₁ l₂ l₃)
   let source := -(D*MirrorLaw.mix x (74586139072314374231347282373261168774524637/81185112398563927405325675947711283334908637 : ℝ) (74591188309369809779166077076981748034172637/81185112398563927405325675947711283334908637 : ℝ) + MirrorLaw.halfVolume i j k + u*(22848978073204770155421811694732805760000/11597873199794846772189382278244469047844091 : ℝ)) / n
   let contrast := -(D*MirrorLaw.mix x (18651793997246664143949310510/2002020115211978146591916347407 : ℝ) (275487844869558297506203870/29880897241969823083461438021 : ℝ) - u*(5746061439068936207578650/2159676499689296814015012241 : ℝ)) / n
   (397748309770313805672638090350695920552521137652918476954573240431435200/58940983808385950894361206392789221366244744983725112195827885123079079017 : ℝ) * (|u|/n*z) ≤ 2*source*contrast*z

private theorem check1 : claim1 := by
  unfold claim1
  intro i j k c₁ c₂ c₃ y₁ y₂ y₃ l₁ l₂ l₃ hc K w x n z hK hw hw' hx hx' hn hn' hz
  have tab := check0
  unfold claim0 at tab
  exact MirrorLaw.every (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) tab i j k c₁ c₂ c₃ y₁ y₂ y₃ l₁ l₂ l₃
    hc hK hw hw' hx hx' hn hn' hz

theorem constraints : (claim0 ∧ claim1) :=
  ⟨check0, check1⟩

end Generated
#print axioms Generated.constraints
#print axioms MirrorLaw.enumerate
#print axioms MirrorLaw.classify
#print axioms MirrorLaw.blend
#print axioms MirrorLaw.wholeEdge
#print axioms MirrorLaw.chargeInterval
#print axioms MirrorLaw.larger
#print axioms MirrorLaw.harmonic
#print axioms MirrorLaw.fromSupport
#print axioms MirrorLaw.uniform
#print axioms MirrorLaw.every
#print axioms MirrorLaw.signs
#print axioms MirrorLaw.sourceGap
#print axioms MirrorLaw.pairGate
#print axioms MirrorLaw.twoSources
