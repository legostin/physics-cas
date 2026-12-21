-- Algebra after reducing the coupled field equations, with scalar orientation fixed.
import PhysicsCAS
import Mathlib.RingTheory.PowerSeries.Order

noncomputable section
namespace Radial
open PowerSeries

-- The arguments q,p below denote the squared fluxes. W G = q + p G².
theorem reciprocal (q p W G H : ℝ⟦X⟧)
    (g : W * G = q + p * G^2) (h : W * H = q + p * H^2) :
    G = H ∨ p * G * H = q := by
  have e : (G-H) * (p * G * H - q) = 0 := by
    linear_combination G * h - H * g
  rw [← order_eq_top, order_mul, ENat.add_eq_top, order_eq_top, order_eq_top,
    sub_eq_zero, sub_eq_zero] at e
  exact e

theorem twoFluxes (q p a b W V G H : ℝ⟦X⟧)
    (hd : q * b ≠ a * p)
    (g : W * G = q + p * G^2) (h : W * H = q + p * H^2)
    (u : V * G = a + b * G^2) (v : V * H = a + b * H^2) : G = H := by
  rcases reciprocal _ _ _ _ _ g h with r | x
  · exact r
  rcases reciprocal _ _ _ _ _ u v with r | y
  · exact r
  exact (hd (by rw [← x, ← y]; ring)).elim

-- Exact loss of sensitivity. This includes the case of infinite order.
theorem orderLoss (q p W V G H : ℝ⟦X⟧)
    (g : W * G = q + p * G^2) (h : V * H = q + p * H^2)
    (hg : G.constantCoeff ≠ 0) (hh : H.constantCoeff ≠ 0) :
    (W - V).order = (G - H).order + (p * G * H - q).order := by
  have e : (W - V) * G * H = (G - H) * (p * G * H - q) := by
    linear_combination H * g - G * h
  have u : G.order = 0 := by
    by_contra hn
    exact hg (order_ne_zero_iff_constCoeff_eq_zero.mp hn)
  have v : H.order = 0 := by
    by_contra hn
    exact hh (order_ne_zero_iff_constCoeff_eq_zero.mp hn)
  rw [← order_mul, ← e, order_mul, order_mul, u, v, add_zero, add_zero]

theorem balanced (W G : ℝ⟦X⟧) (g : W * G = 1 + 1 * G^2)
    (hg : G.constantCoeff ≠ 0) :
    (W - 2).order = (G - 1).order + (G - 1).order := by
  simpa using orderLoss 1 1 W 2 G 1 g (by norm_num) hg (by simp)

-- First metric coefficient after the first mismatch of the effective potential.
-- A and B are the leading differences in s' and N. C is the difference in h.
theorem response (n r N u m a A B C : ℝ)
    (scalar : N * A = a)
    (energy : n * (m+1) * B = -2*r * (N*u*A + u*a))
    (lapse : n * (m+1) * C = 2*r*u*A) :
    n * (m+1) * B = -4*r*u*a ∧ n * (m+1) * (B + 2*N*C) = 0 := by
  constructor
  · linear_combination energy - 2*r*u*scalar
  · linear_combination energy + 2*N*lapse + 2*r*u*scalar

-- If the potential is unknown, a single balanced measurement fixes a combination.
-- Two distinct weights fix the square of the leading coupling, but not its sign.
theorem quadratic (a b U V x y : ℝ) (h : a ≠ b) :
    (U + a*x^2 = V + a*y^2 ∧ U + b*x^2 = V + b*y^2) ↔
    U = V ∧ (x = y ∨ x = -y) := by
  constructor
  · rintro ⟨h₁,h₂⟩
    have e : (a-b) * (x^2-y^2) = 0 := by linear_combination h₁ - h₂
    have p := (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr h)
    have f : (x-y)*(x+y) = 0 := by linear_combination p
    refine ⟨by linear_combination h₁ - a*p, ?_⟩
    simpa only [sub_eq_zero, add_eq_zero_iff_eq_neg] using mul_eq_zero.mp f
  · rintro ⟨rfl, rfl | rfl⟩ <;> constructor <;> ring

end Radial

#print axioms Radial.twoFluxes
#print axioms Radial.balanced
#print axioms Radial.response
#print axioms Radial.quadratic
