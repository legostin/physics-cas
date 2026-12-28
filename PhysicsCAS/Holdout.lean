module

public import PhysicsCAS.Budget

/-! Tests of a frozen waveform, with distinct quantifiers for offsets and affine drift. -/
@[expose] public section
noncomputable section
namespace HoldoutLaw

theorem chord {f d a : ℝ → ℝ} {l t r B y : ℝ}
    (df : ∀ x, HasDerivAt f (d x) x) (dd : ∀ x, HasDerivAt d (a x) x)
    (ha : ∀ x, -B ≤ a x) (hb : 0 ≤ B) (hl : l ≤ t) (hr : t ≤ r)
    (u : f l ≤ y) (v : f r ≤ y) : f t ≤ y + B*(r-l)^2/8 := by
  rcases hl.eq_or_lt with e|s
  · rw [← e]
    exact u.trans (le_add_of_nonneg_right (by positivity))
  rcases hr.eq_or_lt with e|q
  · rw [e]
    exact v.trans (le_add_of_nonneg_right (by positivity))
  have h := BudgetLaw.secant df dd ha s q
  have hj := mul_le_mul_of_nonneg_left u (sub_nonneg.mpr hr)
  have hk := mul_le_mul_of_nonneg_left v (sub_nonneg.mpr hl)
  have hsq := mul_nonneg (mul_nonneg hb (sub_nonneg.mpr (hl.trans hr)))
    (sq_nonneg (r+l-2*t))
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (s.trans q) : 0 < r-l)
  linarith only [hj, hk, hsq, h]

theorem box {f d a : ℝ → ℝ} {l t r B u v : ℝ}
    (df : ∀ x, HasDerivAt f (d x) x) (dd : ∀ x, HasDerivAt d (a x) x)
    (ha : ∀ x, |a x| ≤ B) (hl : l ≤ t) (hr : t ≤ r)
    (p : u ≤ f l ∧ f l ≤ v) (q : u ≤ f r ∧ f r ≤ v) :
    u - B*(r-l)^2/8 ≤ f t ∧ f t ≤ v + B*(r-l)^2/8 := by
  have hb := (abs_nonneg _).trans (ha t)
  refine ⟨?_, chord df dd (fun x => (abs_le.mp (ha x)).1) hb hl hr p.2 q.2⟩
  have h := chord (f := fun x => -(f x)) (d := fun x => -(d x)) (a := fun x => -(a x))
    (fun x => (df x).neg) (fun x => (dd x).neg)
    (fun x => neg_le_neg (abs_le.mp (ha x)).2) hb hl hr (neg_le_neg p.1) (neg_le_neg q.1)
  linarith only [h]

/-- Every point in the interval between two sampled values can be attained. -/
theorem hit {f : ℝ → ℝ} {l r x y a b : ℝ}
    (hf : Continuous f) (hx : x ∈ Set.Icc l r) (hy : y ∈ Set.Icc l r)
    (ha : f x ≤ b) (hb : a ≤ f y) (h : a ≤ b) :
    ∃ t ∈ Set.Icc l r, a ≤ f t ∧ f t ≤ b := by
  by_cases u : a ≤ f x
  · exact ⟨x,hx,u,ha⟩
  have s := isPreconnected_Icc.intermediate_value hx hy hf.continuousOn
    (show a ∈ Set.Icc (f x) (f y) from ⟨(not_le.mp u).le,hb⟩)
  obtain ⟨t,ht,he⟩ := s
  exact ⟨t,ht,by rw [he]; exact ⟨le_rfl,h⟩⟩

theorem miss {x y l r k e p : ℝ}
    (hx : l ≤ x ∧ x ≤ r) (hy : |x-y| ≤ k*e+p)
    (gap : y+k*e+p < l ∨ r < y-k*e-p) : False := by
  rcases abs_le.mp hy with ⟨a,b⟩
  rcases gap with h|h <;> linarith [hx.1,hx.2]

theorem noShift {x y d l r a b : ℝ}
    (hx : x ≤ r) (hy : l ≤ y) (u : a ≤ x+d) (v : y+d ≤ b)
    (gap : b-l < a-r) : False := by linarith

theorem adjustment {x y t u d b l r a c : ℝ}
    (hx : x ≤ r) (hy : l ≤ y)
    (h : a ≤ x+d+b*t) (k : y+d+b*u ≤ c) : (a-r)-(c-l) ≤ b*(t-u) := by
  linarith

theorem inside {x lo hi a b u v : ℝ}
    (hf : lo ≤ x ∧ x ≤ hi) (_hb : a ≤ b)
    (h : u ≤ lo+a ∧ hi+b ≤ v) :
    ∀ d, a ≤ d → d ≤ b → u ≤ x+d ∧ x+d ≤ v := by
  intro d ha hh
  constructor <;> linarith [hf.1,hf.2,h.1,h.2]

theorem reciprocal {x lo hi : ℝ} (h : 0 < lo) (s : lo ≤ x ∧ x ≤ hi) :
    1 / hi ≤ 1 / x ∧ 1 / x ≤ 1 / lo :=
  ⟨one_div_le_one_div_of_le (h.trans_le s.1) s.2, one_div_le_one_div_of_le h s.1⟩

theorem projection {x y c s A : ℝ} (h : c^2+s^2=1)
    (p : x^2+y^2 ≤ A^2) (a : 0 ≤ A) : |x*c+y*s| ≤ A := by
  have b : (x*c+y*s)^2 ≤ A^2 := by
    have v : (x*c+y*s)^2 + (x*s-y*c)^2 = x^2+y^2 := by
      linear_combination (x^2+y^2) * h
    linarith only [v, p, sq_nonneg (x*s-y*c)]
  nlinarith [sq_abs (x*c+y*s), abs_nonneg (x*c+y*s)]

/-- Product of modes plus a free affine part. Frequencies are angular. -/
theorem product {f g u v : ℝ → ℝ} {p q A : ℝ}
    (df : ∀ t, HasDerivAt f (u t) t)
    (dg : ∀ t, HasDerivAt g (v t) t)
    (du : ∀ t, HasDerivAt u (-(p^2)*f t) t)
    (dv : ∀ t, HasDerivAt v (-(q^2)*g t) t)
    (hf : ∀ t, |f t| ≤ A) (hg : ∀ t, |g t| ≤ 1)
    (hu : ∀ t, |u t| ≤ A*p) (hv : ∀ t, |v t| ≤ q) (a b : ℝ) :
    ∃ d z : ℝ → ℝ, (∀ t, HasDerivAt (fun x => a+b*x+f x*g x) (d t) t) ∧
      (∀ t, HasDerivAt d (z t) t) ∧ ∀ t, |z t| ≤ A*(p+q)^2 := by
  refine ⟨fun t => b+(u t*g t+f t*v t),
    fun t => -(p^2+q^2)*(f t*g t) + 2*(u t*v t), ?_, ?_, ?_⟩
  · intro t
    convert (((hasDerivAt_id' t).const_mul b).const_add a).add
      ((df t).mul (dg t)) using 1
    ring
  · intro t
    convert (((du t).mul (dg t)).add ((df t).mul (dv t))).const_add b using 1
    ring
  · intro t
    apply le_trans (abs_add_le _ _)
    rw [abs_mul, abs_neg, abs_of_nonneg (show 0 ≤ p^2+q^2 by positivity), abs_mul,
      abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num), abs_mul]
    have hf' := mul_le_mul (hf t) (hg t) (abs_nonneg _) ((abs_nonneg _).trans (hf t))
    have hu' := mul_le_mul (hu t) (hv t) (abs_nonneg _) ((abs_nonneg _).trans (hu t))
    linarith only [mul_le_mul_of_nonneg_left hf' (show 0 ≤ p^2+q^2 by positivity), hu']

/-- Elimination of the intercept via node bounds for a pair of exposures. -/
theorem forbidden {a b : ℝ} {ι κ : Type} {x lo : ι → ℝ} {y hi : κ → ℝ}
    (u : ∃ i, lo i ≤ a + b*x i) (v : ∃ j, a + b*y j ≤ hi j)
    (bad : ∀ i j, b*(x i-y j) < lo i-hi j) : False := by
  obtain ⟨i,ui⟩ := u
  obtain ⟨j,vj⟩ := v
  linarith [bad i j]

end HoldoutLaw
