-- Whole-circle cap and witnesses for the compiled contrasts only.
-- Exposure bounds, construction of the rows and physical projections are external.
import PhysicsCAS.Tone

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (0 : ℝ) (1 : ℝ) (1 : ℝ) (0 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (1257968153/889515495 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  intro A t hA left right s2 s3
  by_cases h0 : t ≤ (13573/32768 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) left h0 s3 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l0 := (lt_of_not_ge h0).le
  exact ToneLaw.arc hA (by norm_num) (by norm_num) l0 right s2 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim1 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (0 : ℝ) (1 : ℝ) (1 : ℝ) (0 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (1257968153/889515495 : ℝ)

private theorem check1 : claim1 := by
  unfold claim1
  intro A t hA left right s0 s2
  by_cases h0 : t ≤ (13573/32768 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) left h0 s2 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l0 := (lt_of_not_ge h0).le
  exact ToneLaw.arc hA (by norm_num) (by norm_num) l0 right s0 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim2 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (0 : ℝ) (1 : ℝ) (1 : ℝ) (0 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (1257968153/889515495 : ℝ)

private theorem check2 : claim2 := by
  unfold claim2
  intro A t hA left right s0 s1
  by_cases h0 : t ≤ (13573/32768 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) left h0 s0 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l0 := (lt_of_not_ge h0).le
  exact ToneLaw.arc hA (by norm_num) (by norm_num) l0 right s1 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim3 : Prop :=
  ∀ A t : ℝ, 0 ≤ A → 0 ≤ t → t ≤ 1 →
    ToneLaw.Seen A (1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    ToneLaw.Seen A (0 : ℝ) (1 : ℝ) (1 : ℝ) (0 : ℝ) (ToneLaw.px t) (ToneLaw.py t) →
    A ≤ (1257968153/889515495 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  intro A t hA left right s1 s3
  by_cases h0 : t ≤ (13573/32768 : ℝ)
  · exact ToneLaw.arc hA (by norm_num) (by norm_num) left h0 s1 (by norm_num [ToneLaw.Tests, ToneLaw.poly])
  have l0 := (lt_of_not_ge h0).le
  exact ToneLaw.arc hA (by norm_num) (by norm_num) l0 right s3 (by norm_num [ToneLaw.Tests, ToneLaw.poly])

def claim4 : Prop :=
  ∀ A x y : ℝ, 0 ≤ A → x^2+y^2=1 →
    ToneLaw.Seen A (-1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) x y →
    ToneLaw.Seen A (0 : ℝ) (-1 : ℝ) (1 : ℝ) (0 : ℝ) x y →
    ToneLaw.Seen A (0 : ℝ) (1 : ℝ) (1 : ℝ) (0 : ℝ) x y →
    ToneLaw.Seen A (1 : ℝ) (0 : ℝ) (1 : ℝ) (0 : ℝ) x y →
    A / (1 : ℝ) ≤ (1257968153/889515495 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  intro A x y hA hc s0 s1 s2 s3
  rw [div_le_iff₀ (show 0 < (1 : ℝ) by norm_num)]
  rw [show (1257968153/889515495 : ℝ)*(1 : ℝ) = (1257968153/889515495 : ℝ) by norm_num]
  rcases ToneLaw.circle hc with ⟨t,l,h,H|H|H|H⟩
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s2 s3
    exact check0 A t hA l h s2 s3
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s0 s2
    exact check1 A t hA l h (ToneLaw.rot1 s0) (ToneLaw.rot1 s2)
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s0 s1
    exact check2 A t hA l h (ToneLaw.rot2 s0) (ToneLaw.rot2 s1)
  · obtain ⟨hx,hy⟩ := H
    rw [hx,hy] at s1 s3
    exact check3 A t hA l h (ToneLaw.rot3 s1) (ToneLaw.rot3 s3)

def claim5 : Prop :=
  (889515495/1257968153 : ℝ)^2+(889520128/1257968153 : ℝ)^2=1

private theorem check5 : claim5 := by
  unfold claim5
  norm_num

def claim6 : Prop :=
  0 ≤ (889520128/1257968153 : ℝ)

private theorem check6 : claim6 := by
  unfold claim6
  norm_num

def claim7 : Prop :=
  (-1 : ℝ)*(889515495/1257968153 : ℝ)+(0 : ℝ)*(889520128/1257968153 : ℝ) ≤ (1 : ℝ)*(889520128/1257968153 : ℝ)+(0 : ℝ)

private theorem check7 : claim7 := by
  unfold claim7
  norm_num

def claim8 : Prop :=
  (0 : ℝ)*(889515495/1257968153 : ℝ)+(-1 : ℝ)*(889520128/1257968153 : ℝ) ≤ (1 : ℝ)*(889520128/1257968153 : ℝ)+(0 : ℝ)

private theorem check8 : claim8 := by
  unfold claim8
  norm_num

def claim9 : Prop :=
  (0 : ℝ)*(889515495/1257968153 : ℝ)+(1 : ℝ)*(889520128/1257968153 : ℝ) ≤ (1 : ℝ)*(889520128/1257968153 : ℝ)+(0 : ℝ)

private theorem check9 : claim9 := by
  unfold claim9
  norm_num

def claim10 : Prop :=
  (1 : ℝ)*(889515495/1257968153 : ℝ)+(0 : ℝ)*(889520128/1257968153 : ℝ) ≤ (1 : ℝ)*(889520128/1257968153 : ℝ)+(0 : ℝ)

private theorem check10 : claim10 := by
  unfold claim10
  norm_num

theorem constraints : (((claim0 ∧ claim1) ∧ (claim2 ∧ (claim3 ∧ claim4))) ∧ ((claim5 ∧ (claim6 ∧ claim7)) ∧ (claim8 ∧ (claim9 ∧ claim10)))) :=
  ⟨⟨⟨check0, check1⟩, ⟨check2, ⟨check3, check4⟩⟩⟩, ⟨⟨check5, ⟨check6, check7⟩⟩, ⟨check8, ⟨check9, check10⟩⟩⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms ToneLaw.quarter
#print axioms ToneLaw.circle
#print axioms ToneLaw.bernstein
#print axioms ToneLaw.arc
#print axioms ToneLaw.rot1
#print axioms ToneLaw.rot2
#print axioms ToneLaw.rot3
#print axioms ToneLaw.eliminate
#print axioms ToneLaw.combine
#print axioms ToneLaw.windows
#print axioms ToneLaw.projection
