-- Uniform lower bounds from aggregated contrasts. Clock preprocessing, prices,
-- regressions and evaluations of held measurements are external.
import PhysicsCAS.Sweep

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (192401167390177298974 : ℝ) (61330943604582545561 : ℝ) (61330943604582545561 : ℝ) (1028882392320000000000 : ℝ) (292715866840000000000 : ℝ) ∧
      SweepLaw.Cut a b k (908401873940228162737 : ℝ) (-1248169021216601872888 : ℝ) (908401873940228162737 : ℝ) (7419286516960000000000 : ℝ) (1854821629240000000000 : ℝ) ∧
      SweepLaw.Cut a b k (-1238122543397137766159735873531 : ℝ) (1238122543397137766159735873531 : ℝ) (1238122543397137766159735873531 : ℝ) (5267400852458188065444000000000 : ℝ) (5588409291542805830900000000000 : ℝ) ∧
      SweepLaw.Cut a b k (-26467658824016198445331415492387 : ℝ) (-26467658824016198445331415492387 : ℝ) (26467658824016198445331415492387 : ℝ) (22215375109548539717320000000000 : ℝ) (52523851658311114007360000000000 : ℝ)) →
      (0 : ℝ) ≤ k

private theorem check0 : claim0 := by
  unfold claim0
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim1 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (63238095232 : ℝ) (16761904765 : ℝ) (16761904765 : ℝ) (303238095223 : ℝ) (79999999997 : ℝ) ∧
      SweepLaw.Cut a b k (16000000000 : ℝ) (-3352380953 : ℝ) (3352380953 : ℝ) (53942857141 : ℝ) (19352380953 : ℝ) ∧
      SweepLaw.Cut a b k (-25142857145 : ℝ) (105142857142 : ℝ) (25142857145 : ℝ) (214857142846 : ℝ) (130285714287 : ℝ) ∧
      SweepLaw.Cut a b k (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ)) →
      (0 : ℝ) ≤ k

private theorem check1 : claim1 := by
  unfold claim1
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim2 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (49171587984 : ℝ) (50588146351 : ℝ) (33523809545 : ℝ) (320000000000 : ℝ) (80000000000 : ℝ) ∧
      SweepLaw.Cut a b k (1744881816336743782747 : ℝ) (-445600291058647832031 : ℝ) (445600291058647832031 : ℝ) (6226404143000000000000 : ℝ) (2808131097220000000000 : ℝ) ∧
      SweepLaw.Cut a b k (-303665392263393872427 : ℝ) (365733255609956749320 : ℝ) (303665392263393872427 : ℝ) (1665737208825000000000 : ℝ) (499691717000000000000 : ℝ) ∧
      SweepLaw.Cut a b k (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ)) →
      (0 : ℝ) ≤ k

private theorem check2 : claim2 := by
  unfold claim2
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim3 : Prop :=
  ∀ a b k : ℝ, (SweepLaw.Cut a b k (219180148324114777345 : ℝ) (435637503934954240066 : ℝ) (219180148324114777345 : ℝ) (2695668271840000000000 : ℝ) (673917067960000000000 : ℝ) ∧
      SweepLaw.Cut a b k (6439764277601613635714172154249 : ℝ) (-6439764277601613635714172154249 : ℝ) (6439764277601613635714172154249 : ℝ) (37603064636349295938616000000000 : ℝ) (13743628460997029488588000000000 : ℝ) ∧
      SweepLaw.Cut a b k (-1220907333316863136657406361479 : ℝ) (1220907333316863136657406361479 : ℝ) (1220907333316863136657406361479 : ℝ) (8485224265440282155540000000000 : ℝ) (2147952227158266128820000000000 : ℝ) ∧
      SweepLaw.Cut a b k (-9013708264709201232670803298749 : ℝ) (-9013708264709201232670803298749 : ℝ) (9013708264709201232670803298749 : ℝ) (42669899320935052483400000000000 : ℝ) (15412436275126152609640000000000 : ℝ)) →
      (0 : ℝ) ≤ k

private theorem check3 : claim3 := by
  unfold claim3
  intro a b k d
  obtain ⟨r0,r1,r2,r3⟩ := d
  rcases SweepLaw.signs a b with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · exact SweepLaw.certified ha hb r0 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r1 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r2 (by norm_num [SweepLaw.Valid])
  · exact SweepLaw.certified ha hb r3 (by norm_num [SweepLaw.Valid])

def claim4 : Prop :=
  ∀ f a b k : ℝ, (1/5 : ℝ) ≤ f → f ≤ (1/3 : ℝ) →
    ((1/5 : ℝ) ≤ f → f ≤ (7/30 : ℝ) →
      (SweepLaw.Cut a b k (192401167390177298974 : ℝ) (61330943604582545561 : ℝ) (61330943604582545561 : ℝ) (1028882392320000000000 : ℝ) (292715866840000000000 : ℝ) ∧
      SweepLaw.Cut a b k (908401873940228162737 : ℝ) (-1248169021216601872888 : ℝ) (908401873940228162737 : ℝ) (7419286516960000000000 : ℝ) (1854821629240000000000 : ℝ) ∧
      SweepLaw.Cut a b k (-1238122543397137766159735873531 : ℝ) (1238122543397137766159735873531 : ℝ) (1238122543397137766159735873531 : ℝ) (5267400852458188065444000000000 : ℝ) (5588409291542805830900000000000 : ℝ) ∧
      SweepLaw.Cut a b k (-26467658824016198445331415492387 : ℝ) (-26467658824016198445331415492387 : ℝ) (26467658824016198445331415492387 : ℝ) (22215375109548539717320000000000 : ℝ) (52523851658311114007360000000000 : ℝ))) →
    ((7/30 : ℝ) ≤ f → f ≤ (4/15 : ℝ) →
      (SweepLaw.Cut a b k (63238095232 : ℝ) (16761904765 : ℝ) (16761904765 : ℝ) (303238095223 : ℝ) (79999999997 : ℝ) ∧
      SweepLaw.Cut a b k (16000000000 : ℝ) (-3352380953 : ℝ) (3352380953 : ℝ) (53942857141 : ℝ) (19352380953 : ℝ) ∧
      SweepLaw.Cut a b k (-25142857145 : ℝ) (105142857142 : ℝ) (25142857145 : ℝ) (214857142846 : ℝ) (130285714287 : ℝ) ∧
      SweepLaw.Cut a b k (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ))) →
    ((4/15 : ℝ) ≤ f → f ≤ (3/10 : ℝ) →
      (SweepLaw.Cut a b k (49171587984 : ℝ) (50588146351 : ℝ) (33523809545 : ℝ) (320000000000 : ℝ) (80000000000 : ℝ) ∧
      SweepLaw.Cut a b k (1744881816336743782747 : ℝ) (-445600291058647832031 : ℝ) (445600291058647832031 : ℝ) (6226404143000000000000 : ℝ) (2808131097220000000000 : ℝ) ∧
      SweepLaw.Cut a b k (-303665392263393872427 : ℝ) (365733255609956749320 : ℝ) (303665392263393872427 : ℝ) (1665737208825000000000 : ℝ) (499691717000000000000 : ℝ) ∧
      SweepLaw.Cut a b k (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (1 : ℝ))) →
    ((3/10 : ℝ) ≤ f → f ≤ (1/3 : ℝ) →
      (SweepLaw.Cut a b k (219180148324114777345 : ℝ) (435637503934954240066 : ℝ) (219180148324114777345 : ℝ) (2695668271840000000000 : ℝ) (673917067960000000000 : ℝ) ∧
      SweepLaw.Cut a b k (6439764277601613635714172154249 : ℝ) (-6439764277601613635714172154249 : ℝ) (6439764277601613635714172154249 : ℝ) (37603064636349295938616000000000 : ℝ) (13743628460997029488588000000000 : ℝ) ∧
      SweepLaw.Cut a b k (-1220907333316863136657406361479 : ℝ) (1220907333316863136657406361479 : ℝ) (1220907333316863136657406361479 : ℝ) (8485224265440282155540000000000 : ℝ) (2147952227158266128820000000000 : ℝ) ∧
      SweepLaw.Cut a b k (-9013708264709201232670803298749 : ℝ) (-9013708264709201232670803298749 : ℝ) (9013708264709201232670803298749 : ℝ) (42669899320935052483400000000000 : ℝ) (15412436275126152609640000000000 : ℝ))) →
    (0 : ℝ) ≤ k

private theorem check4 : claim4 := by
  unfold claim4
  intro f a b k left right r0 r1 r2 r3
  by_cases h0 : f ≤ (7/30 : ℝ)
  · exact check0 a b k (r0 left h0)
  have l0 := (lt_of_not_ge h0).le
  by_cases h1 : f ≤ (4/15 : ℝ)
  · exact check1 a b k (r1 l0 h1)
  have l1 := (lt_of_not_ge h1).le
  by_cases h2 : f ≤ (3/10 : ℝ)
  · exact check2 a b k (r2 l1 h2)
  have l2 := (lt_of_not_ge h2).le
  exact check3 a b k (r3 l2 right)

theorem constraints : ((claim0 ∧ claim1) ∧ (claim2 ∧ (claim3 ∧ claim4))) :=
  ⟨⟨check0, check1⟩, ⟨check2, ⟨check3, check4⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms SweepLaw.response
#print axioms SweepLaw.sides
#print axioms SweepLaw.combine
#print axioms SweepLaw.cancel
#print axioms SweepLaw.certified
#print axioms SweepLaw.signs
#print axioms SweepLaw.locked
