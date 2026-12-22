module

public import PhysicsCAS.Bridge
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Inverse Binet problem in a one-function areal metric. -/
@[expose] public section
noncomputable section
namespace Repair

def response (f : ℝ → ℝ) (u b : ℝ) :=
  u - u * f u - (b + u^2) * deriv f u / 2

/-- The effective potential generates the response. -/
theorem potential {f : ℝ → ℝ} {u : ℝ} (hf : DifferentiableAt ℝ f u) (b : ℝ) :
    response f u b = u - deriv (fun x => (b+x^2)*f x) u / 2 := by
  have hd := (((hasDerivAt_id' u).pow 2).const_add b).mul hf.hasDerivAt
  erw [response, hd.deriv]
  norm_num [Pi.pow_apply]
  ring

def metric (m d x : ℝ) := 1 - 2*m*x - d*x^2

theorem derivative (m d x : ℝ) :
    HasDerivAt (metric m d) (-2*m-2*d*x) x := by
  have h := ((hasDerivAt_const x (1 : ℝ)).sub
    ((hasDerivAt_id' x).const_mul (2*m))).sub (((hasDerivAt_id' x).pow 2).const_mul d)
  convert h using 1 <;> try rfl
  norm_num [Pi.pow_apply]
  ring

/-- Two values of b at every u suffice to identify a differentiable metric.
    The normalization at u=0 fixes the integration constant. -/
theorem unique {f : ℝ → ℝ} {m d : ℝ} (hf : Differentiable ℝ f) (h₀ : f 0 = 1)
    (h : ∀ u, response f u 1 - response f u 0 = m+d*u) :
    f = metric m d := by
  have hd (x : ℝ) : HasDerivAt (fun t => f t - metric m d t) 0 x := by
    have e := h x
    unfold response at e
    rw [show (0 : ℝ) = deriv f x - (-2*m-2*d*x) by linarith]
    exact (hf x).hasDerivAt.sub (derivative m d x)
  funext x
  have eq := is_const_of_deriv_eq_zero (fun y => (hd y).differentiableAt)
    (fun y => (hd y).deriv) x 0
  simpa [metric, h₀, sub_eq_zero] using eq

/-- Exact integrability conditions for the recovered four-term family. -/
theorem compatibility (m a d c : ℝ) :
    (∃ f : ℝ → ℝ, Differentiable ℝ f ∧ f 0 = 1 ∧
      ∀ u b, response f u b = m*b+a*u^2+d*u*b+c*u^3) ↔
      a = 3*m ∧ c = 2*d := by
  constructor
  · rintro ⟨f, hf, h₀, h⟩
    have e : f = metric m d := unique hf h₀ (by intro u; rw [h, h]; ring)
    subst f
    have h₁ := h 1 0
    have h₂ := h 2 0
    rw [response, (derivative ..).deriv, metric] at h₁ h₂
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨metric m d, fun x => (derivative m d x).differentiableAt,
      by simp [metric], ?_⟩
    intro u b
    rw [response, (derivative ..).deriv, metric]
    ring

/-- Inverting the scaled D/P ratio for a variable offset s. -/
theorem shift {s : ℝ} (hs : 0 ≤ s) :
    let r := (s+1/2)/(s+5/2)
    1/5 ≤ r ∧ r < 1 ∧ (5*r-1)/(2*(1-r)) = s := by
  have hp : 0 < s+5/2 := by linarith
  have hu : (s+1/2)/(s+5/2) < 1 := (div_lt_iff₀ hp).2 (by linarith)
  refine ⟨(le_div_iff₀ hp).2 (by linarith), hu, ?_⟩
  rw [div_eq_iff (ne_of_gt (mul_pos (by norm_num) (sub_pos.mpr hu)))]
  field_simp
  ring

end Repair
