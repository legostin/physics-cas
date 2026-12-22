module

public import PhysicsCAS.Relations

/-! Inversion of an Euler average and exact moment certificates on [0,1]. -/
@[expose] public section
noncomputable section
namespace Continuation
open Set

theorem euler {f : ℝ → ℝ} {x d : ℝ} {j : ℕ} (hj : 0 < j) (h : HasDerivAt f d x) :
    HasDerivAt (fun t => t^j * f t)
      ((j:ℝ) * x^(j-1) * (f x + x*d/j)) x := by
  have hj' : (j:ℝ) ≠ 0 := by positivity
  convert ((hasDerivAt_id' x).pow j).mul h using 1
  simp only [Pi.pow_apply, mul_one]
  have hx : x^j = x^(j-1)*x := by rw [← pow_succ, Nat.sub_add_cancel hj]
  rw [hx]
  field_simp

theorem weighted {n : ℕ} (w a b : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i, a i ≤ b i) : ∑ i, w i * a i ≤ ∑ i, w i * b i :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i)

theorem joinSlope {x y z u v w : ℝ} (hxy : x < y) (hyz : y < z) :
    (v-u)/(y-x) ≤ (w-v)/(z-y) ↔ v ≤ ((z-y)*u+(y-x)*w)/(z-x) := by
  rw [div_le_div_iff₀ (sub_pos.mpr hxy) (sub_pos.mpr hyz),
    le_div_iff₀ (sub_pos.mpr (hxy.trans hyz))]
  constructor <;> intro h <;> linarith

/-- The unit integral specified by an antiderivative. -/
def UnitMass (f : ℝ → ℝ) (m : ℝ) : Prop :=
  ∃ G : ℝ → ℝ, (∀ x, HasDerivAt G (f x) x) ∧ G 1 - G 0 = m

theorem unique {f : ℝ → ℝ} {m n : ℝ} (hm : UnitMass f m) (hn : UnitMass f n) :
    m = n := by
  obtain ⟨g,hg,rfl⟩ := hm
  obtain ⟨h,hh,rfl⟩ := hn
  let G := fun t => g t - g 0
  let H := fun t => h t - h 0
  have a : ∀ t, HasDerivAt G (f t) t := fun t => (hg t).sub_const _
  have b : ∀ t, HasDerivAt H (f t) t := fun t => (hh t).sub_const _
  exact eq_of_has_deriv_right_eq (fun t _ => (a t).hasDerivWithinAt)
    (fun t _ => (b t).hasDerivWithinAt)
    (fun t _ => (a t).continuousAt.continuousWithinAt)
    (fun t _ => (b t).continuousAt.continuousWithinAt)
    (by simp [G,H]) 1 (right_mem_Icc.mpr zero_le_one)

theorem monomial (k : ℕ) (a : ℝ) :
    UnitMass (fun x => a * x^k) (a / (k+1)) := by
  refine ⟨fun x => a / (k+1) * x^(k+1), fun x => ?_, ?_⟩
  · convert ((hasDerivAt_id' x).pow (k+1)).const_mul (a/((k:ℝ)+1)) using 1
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_one]
    field_simp
  · simp

theorem plus {f g : ℝ → ℝ} {m n : ℝ} (a : UnitMass f m) (b : UnitMass g n) :
    UnitMass (fun x => f x + g x) (m+n) := by
  obtain ⟨F,hF,rfl⟩ := a
  obtain ⟨G,hG,rfl⟩ := b
  exact ⟨fun x => F x + G x, fun t => (hF t).add (hG t), by ring⟩

/-- A cubic density vanishing at zero cannot have mean below 23/65.
    Only its signs at two interior rational points are needed. -/
theorem cubic {a b c m : ℝ} (K : ℝ → ℝ)
    (form : ∀ v, K v = a*v+b*v^2+c*v^3)
    (positive : ∀ v ∈ Icc (0:ℝ) 1, 0 ≤ K v)
    (mass : UnitMass K 1) (first : UnitMass (fun v => v*K v) m) :
    23/65 ≤ m := by
  have k : K = fun x => a*x^1+b*x^2+c*x^3 := by
    funext x; rw [form]; ring
  have k' : (fun x => x*K x) = fun x => a*x^2+b*x^3+c*x^4 := by
    funext x; rw [form]; ring
  rw [k'] at first
  rw [k] at mass
  have n := unique mass (plus (plus (monomial 1 a) (monomial 2 b)) (monomial 3 c))
  have z := unique first (plus (plus (monomial 2 a) (monomial 3 b)) (monomial 4 c))
  have u := positive (5/6) (by constructor <;> norm_num)
  have v := positive (7/8) (by constructor <;> norm_num)
  rw [form] at u v
  norm_num at n z
  linarith only [n,z,u,v]

/-- An explicit normalized density at degree four, for every permitted mix. -/
def density (t v : ℝ) := (1-t)*20*v*(1-v)^3 + t*5*v^4

theorem quartic {t : ℝ} (h : t ∈ Ioc (0:ℝ) 1) :
    (∀ v ∈ Icc (0:ℝ) 1, 0 ≤ density t v) ∧ density t 0 = 0 ∧
    0 < density t 1 ∧ UnitMass (density t) 1 ∧
    UnitMass (fun v => v*density t v) (1/3+t/2) := by
  have h₁ := h.1
  have h₂ := sub_nonneg.mpr h.2
  set a := (1-t)*20
  set d := 5*t-a
  have p := plus (plus (plus (monomial 1 a) (monomial 2 (-3*a))) (monomial 3 (3*a))) (monomial 4 d)
  have q := plus (plus (plus (monomial 2 a) (monomial 3 (-3*a))) (monomial 4 (3*a))) (monomial 5 d)
  refine ⟨?_, by simp [density], ?_, ?_, ?_⟩
  · intro v hv
    have hv₁ := hv.1
    have hv₂ := sub_nonneg.mpr hv.2
    unfold density
    positivity
  · simp only [density, one_pow, sub_self, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, mul_zero, zero_add, mul_one]
    positivity
  · convert p using 1
    · funext x; unfold density; dsimp [a,d]; ring
    · norm_num [a,d]; ring
  · convert q using 1
    · funext x; unfold density; dsimp [a,d]; ring
    · norm_num [a,d]; ring

end Continuation
