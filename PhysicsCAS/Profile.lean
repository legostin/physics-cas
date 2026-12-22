module

public import PhysicsCAS.Resolve
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Convex.Function

/-! Interval observations of monotone fields and shape constraints. -/
@[expose] public section
noncomputable section
namespace Profile

/-- Independent uncertain abscissae need just two endpoint tests. -/
theorem box {f : ℝ → ℝ} {a b l h : ℝ} (hab : a ≤ b) (hlh : l ≤ h)
    (hf : ContinuousOn f (Set.Icc a b)) (hm : Monotone f) :
    (∃ x ∈ Set.Icc a b, f x ∈ Set.Icc l h) ↔ f a ≤ h ∧ l ≤ f b := by
  constructor
  · rintro ⟨x, ⟨ha,hb⟩, hx, hy⟩
    exact ⟨(hm ha).trans hy, hx.trans (hm hb)⟩
  · rintro ⟨ha,hb⟩
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc hab hf
      (show max (f a) l ∈ Set.Icc (f a) (f b) from
        ⟨le_max_left _ _, max_le (hm hab) hb⟩)
    exact ⟨x,hx,he.symm ▸ (show max (f a) l ∈ Set.Icc l h from
      ⟨le_max_right _ _, max_le ha hlh⟩)⟩

theorem order {f : ℝ → ℝ} (hm : MonotoneOn f (Set.Ici 0)) (x y : ℝ)
    (hx : 0 ≤ x) (hxy : x ≤ y) : f x ≤ f y :=
  hm hx (hx.trans hxy) hxy

/-- Concrete secants, including those from the origin, with both weights checked. -/
theorem chord {f : ℝ → ℝ} (hc : ConcaveOn ℝ (Set.Ici 0) f) (x y z t u : ℝ)
    (hx : 0 ≤ x) (hz : 0 ≤ z) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (hs : t+u=1) (he : t*x+u*z=y) : t*f x + u*f z ≤ f y := by
  have h := hc.2 (show x ∈ Set.Ici (0:ℝ) from hx) (show z ∈ Set.Ici (0:ℝ) from hz) ht hu hs
  simpa only [smul_eq_mul, he] using h

theorem ray {f : ℝ → ℝ} (hf : ∃ m : ℝ, ∀ x : ℝ, f x = m*x)
    (x y t : ℝ) (he : t*x=y) : t*f x ≤ f y := by
  obtain ⟨m,hm⟩ := hf
  rw [hm,hm,← he]
  exact le_of_eq (by ring)

/-- The rectangular relaxation is necessary even when the lower residual is negative. -/
theorem radial {a b t l h v : ℝ} (ha : 0 < a) (hat : a ≤ t) (htb : t ≤ b)
    (hv : 0 ≤ v) (hl : t*l ≤ v) (hh : v ≤ t*h) : a*l ≤ v ∧ v ≤ b*h := by
  have hp : 0 ≤ h := by
    by_contra! neg
    exact (not_lt_of_ge (hv.trans hh)) (mul_neg_of_pos_of_neg (ha.trans_le hat) neg)
  refine ⟨?_, hh.trans (mul_le_mul_of_nonneg_right htb hp)⟩
  rcases le_total 0 l with pos | neg
  · exact (mul_le_mul_of_nonneg_right hat pos).trans hl
  · exact (mul_nonpos_of_nonneg_of_nonpos ha.le neg).trans hv

/-- Normalize a circular speed observation by the shared distance and velocity factors. -/
theorem mass {d s R : ℝ} (hd : 0 < d) (hs : 0 < s) (hr : 0 < R)
    (V B M : ℝ) (he : (s*V)^2 = d*B + M/(d*R)) :
    R*V^2 = d/s^2*(R*B) + M/(d*s^2) := by
  field_simp at he ⊢
  nlinarith

/-- NFW density times radius is decreasing for positive scale length. -/
theorem nfw {c a x y : ℝ} (hc : 0 ≤ c) (ha : 0 < a)
    (hx : 0 < x) (hxy : x ≤ y) :
    y*(c/(y*(a+y)^2)) ≤ x*(c/(x*(a+x)^2)) := by
  have hy := hx.trans_le hxy
  rw [← mul_div_assoc, mul_div_mul_left _ _ hy.ne',
      ← mul_div_assoc, mul_div_mul_left _ _ hx.ne']
  exact div_le_div_of_nonneg_left hc (by positivity) (by nlinarith)

end Profile
