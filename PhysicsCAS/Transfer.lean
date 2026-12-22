module

public import PhysicsCAS.Mixtures
public import Mathlib.Analysis.Real.Pi.Bounds
public import PhysicsCAS.Spectra

/-! Filter out two exponential lines and an arbitrary offset from four
    observations. No sign or amplitude assumptions on the nuisance terms. -/
@[expose] public section
noncomputable section
namespace Transfer
open Layered

def signal (r s t a b c f : ℝ) (i : ℕ) := a*r^i + b*s^i + c + f*t^i

def response (r s t : ℝ) := (r-t)*(t-s)*(1-t)

def contrast (r s : ℝ) (y : ℕ → ℝ) :=
  (0-r*s)*y 0 + (r+s+r*s)*y 1 + (0-(1+(r+s)))*y 2 + y 3

theorem identity (r s t a b c f : ℝ) :
    contrast r s (signal r s t a b c f) = f * response r s t := by
  unfold contrast signal response
  ring

def budget (r s d y₀ y₁ y₂ y₃ e₀ e₁ e₂ e₃ : ℝ) :=
  upper ((0-r*s)*d) y₀ e₀ + upper ((r+s+r*s)*d) y₁ e₁ +
  upper ((0-(1+(r+s)))*d) y₂ e₂ + upper (1*d) y₃ e₃

theorem noisy (r s t a b c f d y₀ y₁ y₂ y₃ e₀ e₁ e₂ e₃ : ℝ)
    (h₀ : |signal r s t a b c f 0-y₀| ≤ e₀)
    (h₁ : |signal r s t a b c f 1-y₁| ≤ e₁)
    (h₂ : |signal r s t a b c f 2-y₂| ≤ e₂)
    (h₃ : |signal r s t a b c f 3-y₃| ≤ e₃) :
    f * response r s t * d ≤ budget r s d y₀ y₁ y₂ y₃ e₀ e₁ e₂ e₃ := by
  rw [← identity r s t a b c f]
  unfold contrast budget
  linear_combination one_bound ((0-r*s)*d) _ _ _ h₀ +
    one_bound ((r+s+r*s)*d) _ _ _ h₁ + one_bound ((0-(1+(r+s)))*d) _ _ _ h₂ +
    one_bound (1*d) _ _ _ h₃

theorem bound {f p l u x x₁ x₂ y y₁ y₂ w : ℝ}
    (hp : Box p l u) (hx : Box x x₁ x₂) (hy : Box y y₁ y₂)
    (hpos : 0 < l) (hw : 0 ≤ w) (ha : x₂ ≤ w*l) (hb : y₂ ≤ w*l)
    (h₁ : f*p*1 ≤ x) (h₂ : f*p*(-1) ≤ y) : |f| ≤ w := by
  apply le_of_mul_le_mul_right _ (hpos.trans_le hp.1)
  have h := mul_le_mul_of_nonneg_left hp.1 hw
  rw [show |f| * p = |f*p| by rw [abs_mul, abs_of_pos (hpos.trans_le hp.1)]]
  exact (abs_le.mpr ⟨by linarith only [h₂,hy.2,hb,h], by linarith only [h₁,hx.2,ha,h]⟩)

theorem incompatible {g k v w G K V : ℝ} (hv : V < v) (hf : |g*k*v| ≤ w)
    (hg : G ≤ |g|) (hk : K ≤ |k|) (pk : 0 ≤ K) (pv : 0 ≤ V)
    (h : w < G*K*V) : False := by
  rw [abs_mul, abs_mul] at hf
  have prod := mul_le_mul hg hk pk (abs_nonneg _)
  have lower := mul_le_mul prod (hv.le.trans (le_abs_self v)) pv (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  exact (not_lt_of_ge (lower.trans hf)) h

end Transfer
