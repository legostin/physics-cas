-- Algebraic obstruction after reducing the angular and radial metric equations.
-- The continuum field equations and the inverse-radius reduction are external.
import PhysicsCAS.Lab

noncomputable section
namespace Curved

private theorem extend {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x : ℝ, x ≠ 0 → f x = g x) : ∀ x, f x = g x := by
  have hs : Set.EqOn f g ({0}ᶜ : Set ℝ) := by
    intro x hx
    exact h x hx
  exact congrFun (Continuous.ext_on (dense_compl_singleton 0) hf hg hs)

theorem orderGap (a b : ℝ) (k : ℕ) (f g : ℝ → ℝ)
    (hf : Continuous f) (hg : Continuous g) (f0 : f 0 ≠ 0) (g0 : g 0 ≠ 0)
    (h : ∀ x : ℝ, x ≠ 0 → (a + b*x) * f x = x^(k+2) * g x) : False := by
  have e := extend (f := fun x => (a + b*x) * f x) (g := fun x => x^(k+2) * g x)
    (by fun_prop) (by fun_prop) h 0
  have ha : a = 0 := by
    apply (mul_eq_zero.mp (show a * f 0 = 0 by simpa [pow_add] using e)).resolve_right f0
  have h' : ∀ x : ℝ, x ≠ 0 → b * f x = x^(k+1) * g x := by
    intro x hx
    apply mul_left_cancel₀ hx
    have hh := h x hx
    rw [ha, zero_add, pow_succ x (k+1)] at hh
    simpa only [mul_comm, mul_assoc, mul_left_comm] using hh
  have e' := extend (f := fun x => b * f x) (g := fun x => x^(k+1) * g x)
    (by fun_prop) (by fun_prop) h' 0
  have hb : b = 0 :=
    (mul_eq_zero.mp (show b * f 0 = 0 by simpa [pow_succ] using e')).resolve_right f0
  apply g0
  apply extend hg (continuous_const (y := (0 : ℝ))) _ 0
  intro x hx
  apply (mul_eq_zero.mp (show x^(k+2) * g x = 0 by rw [← h x hx, ha, hb]; ring)).resolve_left
  exact pow_ne_zero _ hx

-- Pole order p = n + 2. C denotes the sum of squared Maxwell charges.
theorem higherPole (n : ℕ) (M C b d s H beta : ℝ)
    (hH : H ≠ 0) (hc : beta ≠ 0)
    (h : ∀ x : ℝ, x ≠ 0 →
      (2*b-C+5*d*x) * (1-s*x)^(2*(n+2)+1) =
        x^(2*n+2) * (beta*H^2 * (x^2*(2*b+5*d*x)*(1-s*x)
          + ((n:ℝ)+2)*(2-6*M*x+4*b*x^2+5*d*x^3)))) : False := by
  refine orderGap (2*b-C) (5*d) (2*n) (fun x => (1-s*x)^(2*(n+2)+1))
    (fun x => beta*H^2 * (x^2*(2*b+5*d*x)*(1-s*x)
      + ((n:ℝ)+2)*(2-6*M*x+4*b*x^2+5*d*x^3))) (by fun_prop) (by fun_prop) ?_ ?_ h
  · simp
  · have hn : (n:ℝ)+2 ≠ 0 := by positivity
    simp [hc, hH, hn]

end Curved
#print axioms Curved.higherPole
