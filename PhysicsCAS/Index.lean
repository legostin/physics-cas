module

public import PhysicsCAS.Implicit

/-! Secant constraints for unknown responses of a positive linear index. -/
@[expose] public section
noncomputable section
namespace IndexLaw

/-- Directed pair of bounds. In log coordinates the secant slope is in [1/2, 1]. -/
def Sector (x u y v : ℝ) : Prop :=
  (x ≤ u → u*y^2 ≤ x*v^2) ∧ (u ≤ x → u*y ≤ x*v)

private theorem ordered {a b c d x u C : ℝ} {p r : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hx : 0 < x) (hu : x ≤ u) (hC : 0 < C)
    (hp : 0 < p) (hr : 0 < r) (h1 : a^2 = c*x) (h2 : b^2 = d*u)
    (e1 : a^p + C*c^r = 1) (e2 : b^p + C*d^r = 1) :
    a ≤ b ∧ d ≤ c := by
  have hdc : d ≤ c := by
    by_contra! h
    have hs := mul_le_mul h.le hu hx.le hd.le
    have hab : a ≤ b := by nlinarith
    have hlt := add_lt_add_of_le_of_lt (pow_le_pow_left₀ ha.le hab p)
      (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ h hc.le hr.ne') hC)
    linarith
  refine ⟨?_, hdc⟩
  by_contra! h
  have hlt := add_lt_add_of_lt_of_le (pow_lt_pow_left₀ h hb.le hp.ne')
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd.le hdc r) hC.le)
  linarith

/-- Both power indices are arbitrary. No differentiation of the branch is needed. -/
theorem trinomials {x u y v C : ℝ} {p r : ℕ}
    (hx : 0 < x) (hu : 0 < u) (hy : 0 < y) (hv : 0 < v) (hC : 0 < C)
    (hp : 0 < p) (hr : 0 < r)
    (e1 : (x/y)^p + C*(x/y^2)^r = 1)
    (e2 : (u/v)^p + C*(u/v^2)^r = 1) : Sector x u y v := by
  have h1 : (x/y)^2 = (x/y^2)*x := by field_simp
  have h2 : (u/v)^2 = (u/v^2)*u := by field_simp
  constructor
  · intro h
    apply (div_le_div_iff₀ (by positivity : 0 < v^2) (by positivity : 0 < y^2)).mp
    exact (ordered (by positivity) (by positivity) (by positivity) (by positivity)
      hx h hC hp hr h1 h2 e1 e2).2
  · intro h
    apply (div_le_div_iff₀ hv hy).mp
    exact (ordered (by positivity) (by positivity) (by positivity) (by positivity)
      hu h hC hp hr h2 h1 e2 e1).1

theorem ratio {x u y v t : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ht : 0 < t) (h : t*v ≤ y) (law : Sector x u y v) :
    min t (t^2)*u ≤ x := by
  rcases le_total x u with hx|hx
  · apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hu.le)
    apply le_of_mul_le_mul_right _ (by positivity : 0 < v^2)
    calc
      t^2*u*v^2 = u*(t*v)^2 := by ring
      _ ≤ u*y^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) hu.le
      _ ≤ x*v^2 := law.1 hx
  · apply le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hu.le)
    apply le_of_mul_le_mul_right _ hv
    calc
      t*u*v = u*(t*v) := by ring
      _ ≤ u*y := mul_le_mul_of_nonneg_left h hu.le
      _ ≤ x*v := law.2 hx

/-- One gain for two measurements cancels, even without numerical bounds. -/
theorem cancelGain {l h g y v : ℝ} (hl : 0 < l) (hh : 0 < h)
    (hy : g*l ≤ y) (hv : v ≤ g*h) : (l/h)*v ≤ y := by
  calc
    _ ≤ l/h*(g*h) := mul_le_mul_of_nonneg_left hv (by positivity)
    _ = g*l := by field_simp
    _ ≤ y := hy

theorem orderedInputs {x u y v : ℝ} (h : v < y) (law : x ≤ u → y ≤ v) : u < x :=
  lt_of_not_ge (fun hx => h.not_ge (law hx))

end IndexLaw

namespace IndexLaw

/-- Change the radius convention without tying the two gains together.
The rescaled slopes give the same sources, with a no larger B minus A. -/
theorem transport {a b d e l h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : 0 < l) (hd : l ≤ d) (he : 0 < e) (hh : e ≤ h) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ A*l=a*d ∧ B*h=b*e ∧ B-A ≤ b-a := by
  have hp := he.trans_le hh
  have hq := hl.trans_le hd
  refine ⟨a*d/l, b*e/h, by positivity, by positivity, div_mul_cancel₀ _ hl.ne',
    div_mul_cancel₀ _ hp.ne', sub_le_sub ?_ ?_⟩
  · exact (div_le_iff₀ hp).mpr (mul_le_mul_of_nonneg_left hh hb)
  · exact (le_div_iff₀ hl).mpr (mul_le_mul_of_nonneg_left hd ha)

/-- A signed difference bounded above by a nonnegative cap can be encoded
as two nonnegative additions, with only the B addition capped. -/
theorem offsets {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 0 ≤ t)
    (hd : b-a ≤ t) : ∃ k u v : ℝ, 0 ≤ k ∧ 0 ≤ u ∧ 0 ≤ v ∧ v ≤ t ∧
    a = k+u ∧ b = k+v := by
  rcases le_total a b with h|h
  · exact ⟨a, 0, b-a, ha, le_rfl, sub_nonneg.mpr h, hd, by ring, by ring⟩
  · exact ⟨b, a-b, 0, hb, sub_nonneg.mpr h, le_rfl, ht, by ring, by ring⟩

end IndexLaw

namespace IndexLaw

def bend (a b x : ℝ) := min (a*x) (b*x^2)

theorem bendPositive {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    0 < bend a b x := lt_min (by positivity) (by positivity)

/-- The response is the positive square root of the bend. -/
theorem bendSector {a b x u y v : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hu : 0 < u) (hy : 0 < y) (hv : 0 < v)
    (eq : y^2 = bend a b x) (ev : v^2 = bend a b u) : Sector x u y v := by
  unfold bend at eq ev
  have hy1 := eq.le.trans (min_le_left _ _)
  have hy2 := eq.le.trans (min_le_right _ _)
  constructor
  · intro h
    rw [ev, mul_min_of_nonneg _ _ hx.le]
    refine le_min ?_ ?_
    · linear_combination u*hy1
    · linear_combination u*hy2 + b*x*u*h
  · intro h
    have hh : (u*y)^2 ≤ (x*v)^2 := by
      rw [mul_pow, mul_pow, ev, mul_min_of_nonneg _ _ (sq_nonneg x)]
      refine le_min ?_ ?_
      · linear_combination u^2*hy1 + a*x*u*h
      · linear_combination u^2*hy2
    nlinarith [mul_pos hu hy, mul_pos hx hv]

end IndexLaw
