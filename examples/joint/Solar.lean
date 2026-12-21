-- Statements about three chosen closed strips. No statistical interpretation is assumed.
import PhysicsCAS

noncomputable section
namespace Solar

def earth (m e : ℝ) : Prop :=
  -91/10 ≤ -33/10*m - 19/10*e ∧ -33/10*m - 19/10*e ≤ 61/10 ∧
  -330 ≤ -178/25*m - 773/500*e ∧ -178/25*m - 773/500*e ≤ 390

def signal (m e : ℝ) : ℝ := -513/100*m - 493/500*e

def fits (r m e : ℝ) : Prop := r * |signal m e| ≤ 210

-- The existential and universal nuisance-parameter problems have opposite endpoints.
theorem eliminate (l h m e : ℝ) (hlh : l ≤ h) :
    ((∃ r, l ≤ r ∧ r ≤ h ∧ fits r m e) ↔ fits l m e) ∧
    ((∀ r, l ≤ r → r ≤ h → fits r m e) ↔ fits h m e) := by
  unfold fits
  constructor
  · constructor
    · rintro ⟨r, hr, _, ok⟩
      exact (mul_le_mul_of_nonneg_right hr (abs_nonneg _)).trans ok
    · exact fun ok => ⟨l, le_rfl, hlh, ok⟩
  · constructor
    · exact fun ok => ok h hlh le_rfl
    · intro ok r _ hr
      exact (mul_le_mul_of_nonneg_right hr (abs_nonneg _)).trans ok

theorem range (m e : ℝ) (p : earth m e) :
    -1074155513/4213100 ≤ signal m e ∧ signal m e ≤ 1270317503/4213100 := by
  unfold signal
  rcases p with ⟨h1,h2,h3,h4⟩
  constructor <;> linarith

-- Both endpoints are attained. This fixes the exact threshold of redundancy.
theorem threshold (r : ℝ) (hr : 0 ≤ r) :
    (∀ m e, earth m e → fits r m e) ↔ r ≤ 126393000/181473929 := by
  constructor
  · intro ok
    have p := ok (-3775343/42131) (6758960/42131) (by norm_num [earth])
    norm_num [fits, signal, abs_of_pos] at p
    linarith
  · intro h m e p
    obtain ⟨a,b⟩ := range m e p
    have hu : |signal m e| ≤ 1270317503/4213100 := abs_le.mpr ⟨by linarith, b⟩
    unfold fits
    apply (mul_le_mul_of_nonneg_left hu hr).trans
    linarith

theorem endpoints :
    (∀ m e, earth m e → fits (3/4) m e → -5662160/42131 ≤ e ∧ e ≤ 231115/1546) ∧
    (earth (3182153/42131) (-5662160/42131) ∧ fits (3/4) (3182153/42131) (-5662160/42131)) ∧
    (earth (-128803/1546) (231115/1546) ∧ fits (3/4) (-128803/1546) (231115/1546)) ∧
    (∀ m e, earth m e → fits 1 m e → -1207155/10822 ≤ e ∧ e ≤ 176115/1546) ∧
    (earth (2025073/32466) (-1207155/10822) ∧ fits 1 (2025073/32466) (-1207155/10822)) ∧
    (earth (-291409/4638) (176115/1546) ∧ fits 1 (-291409/4638) (176115/1546)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (intro m e p f
       obtain ⟨a,b,c,d⟩ := p
       have h := abs_le.mp (show |signal m e| ≤ _ from le_refl _)
       unfold fits signal at f
       unfold signal at h
       constructor <;> linarith)
    | norm_num [earth, fits, signal, abs_of_pos, abs_of_neg]

end Solar

#print axioms Solar.eliminate
#print axioms Solar.range
#print axioms Solar.threshold
#print axioms Solar.endpoints
