module

public import PhysicsCAS.Hidden
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-! Arrival-time measurements for colliding plane pulses. -/
@[expose] public section
noncomputable section
namespace Collision
open Filter Topology

/-- Electric and magnetic data in a transverse channel split into two waves. -/
theorem split (e h : ℝ) :
    (e+h)/2 + (e-h)/2 = e ∧ (e+h)/2 - (e-h)/2 = h := by
  constructor <;> ring

theorem flux (a b : ℝ) : ((a+b)^2 - (a-b)^2)/2 = 2*a*b := by ring

/-- Integration by parts for the centroid, using primitives.
The power r of the incoming profile is n+2. M includes the Euler factor r. -/
theorem moment (n : ℕ) (f G M : ℝ → ℝ) (hf : Differentiable ℝ f) (h1 : f 1 = 0)
    (hG : ∀ t, HasDerivAt G (f t ^ (n+2)) t)
    (hM : ∀ t, HasDerivAt M (t * f t * ((n:ℝ)+2) * deriv (f ^ (n+1)) t) t) :
    M 1 - M 0 = -((n:ℝ)+1) * (G 1 - G 0) := by
  let H (t : ℝ) := M t + ((n:ℝ)+1) * (G t - t * (f t ^ (n+2)))
  have hh (t : ℝ) : HasDerivAt H 0 t := by
    have hd := (hf t).hasDerivAt
    have hp := (hasDerivAt_id' t).mul (hd.pow (n+2))
    have hj := (hM t).add (((hG t).sub hp).const_mul ((n:ℝ)+1))
    change HasDerivAt (M + (fun y => ((n:ℝ)+1) * (G y - y * (f ^ (n+2)) y))) 0 t
    convert hj using 1
    rw [(hd.pow (n+1)).deriv]
    simp only [Pi.pow_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
      show n + 2 - 1 = n + 1 by omega, pow_succ]
    ring
  have h := is_const_of_deriv_eq_zero (fun t => (hh t).differentiableAt)
    (fun t => (hh t).deriv) 1 0
  simp only [H, h1, zero_pow (by omega : n + 2 ≠ 0), mul_zero, zero_mul, sub_zero] at h
  linarith

/-- Third-order pulse distortions also contribute to fourth-order timing. -/
theorem cascade (p uv uu s j g : ℝ) :
    uu*s/16 - uu*s/16 + (-(3*p)/2 + (uv+2*uv)/8)*(-2*j/3)*g =
    (p-uv/4)*j*g := by ring

/-- With known lower orders, a nonzero timing scale separates two laws. -/
theorem separate {s a b k : ℝ} (hs : 0 < s) :
    s*(a+k) = s*(b+k) ↔ a = b := by
  rw [mul_right_inj' hs.ne', add_left_inj]

/-- A normalized second measurement can contain twice the first coupling squared. -/
theorem recover {x y a b : ℝ} (h₁ : x = a) (h₂ : y + 2*x^2 = b) :
    y = b - 2*a^2 := by rw [← h₁, ← h₂]; ring

/-- Normalized sixth-order delay, after the direct interaction, longitudinal
response and repeated scattering contributions have been compiled. -/
def signTest (k t : ℝ) : ℝ := k - (1+3*k*t)^2 - t/2*(1+k*t)^3

theorem sixth (k d : ℝ) :
    32*k*d^2 - (8*d+24*k*d^5)^2/2 - (4*d^2*(1+k*d^4))^3/4 =
    32*d^2 * signTest k (d^4) := by
  unfold signTest
  ring

theorem below {k t : ℝ} (hk : k ≤ 1) (ht : 0 < t) (h : 0 < 1+k*t) :
    signTest k t < 0 := by
  have hlast : 0 < t/2*(1+k*t)^3 := by positivity
  unfold signTest
  rcases le_total k 0 with hneg | hpos
  · linarith [sq_nonneg (1+3*k*t)]
  · have hc : 1 ≤ 1+3*k*t := by linarith [mul_nonneg hpos ht.le]
    linarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ 1+3*k*t by linarith)]

theorem above {k : ℝ} (hk : 1 < k) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 < signTest k t := by
  have h : Continuous (signTest k) := by
    unfold signTest
    fun_prop
  exact h.continuousAt.eventually (lt_mem_nhds (by simpa [signTest] using hk))

end Collision
