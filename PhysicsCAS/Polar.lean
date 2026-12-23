module

public import PhysicsCAS.Atlas

/-! Paired response probes and two-field spectra. -/
@[expose] public section
noncomputable section
namespace Polar

variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- A matrix order interval bounds every measured scalar, even on its kernel. -/
theorem ellipsoid (C D : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (u v : E)
    (sym : D u v = D v u) (upper : ∀ x, D x x ≤ C x x)
    (lower : ∀ x, -D x x ≤ C x x) :
    (D v u)^2 ≤ C u u * C v v := by
  have h (s t : ℝ) : 2*s*t*D v u ≤ s^2*C u u + t^2*C v v := by
    have hp := upper (s • u + t • v)
    have hn := lower (s • u - t • v)
    simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, smul_eq_mul, sym] at hp hn
    linarith
  have hc : 0 ≤ C u u := by linarith [upper u, lower u]
  rcases hc.eq_or_lt with hz|hp
  · by_cases he : D v u = 0
    · rw [he, ← hz]
      norm_num
    · have bad := h ((C v v + 1)/(2*D v u)) 1
      rw [← hz] at bad
      rw [show 2*((C v v + 1)/(2*D v u))*1*D v u=C v v + 1 by field_simp] at bad
      linarith
  · apply le_of_mul_le_mul_left _ hp
    linarith [h (D v u) (C u u)]

/-- The endpoint perturbation built from a probe and its partner obeys
both order bounds. The hypothesis is the paired Gram inequality. -/
theorem endpoint {a b c t : ℝ} (ht : 0 < t) (gram : a^2+b^2 ≤ t*c) :
    -c ≤ (a^2-b^2)/t ∧ (a^2-b^2)/t ≤ c := by
  rw [le_div_iff₀ ht, div_le_iff₀ ht]
  constructor <;> linarith [sq_nonneg a, sq_nonneg b]

/-- Two indistinguishable endpoints force a worst-case error. -/
theorem minimax {a r guess err : ℝ}
    (low : guess-(a-r) ≤ err) (high : (a+r)-guess ≤ err) : r ≤ err := by
  linarith

/-- A spectator at an electric background has trace s+1/s precisely on
the unit circle of coefficients, for nonzero radius. -/
theorem circle {a r u v w t : ℝ} (hr : 0 < r) (scale : a^2-r^2=1)
    (realPart : w=a-r*u) (imagPart : t=r*v) :
    (w^2+t^2+1=2*a*w ↔ u^2+v^2=1) := by
  have eq : w^2+t^2+1-2*a*w=r^2*(u^2+v^2-1) := by
    rw [realPart, imagPart]
    linear_combination -scale
  rw [← sub_eq_zero, eq, mul_eq_zero, or_iff_right (pow_ne_zero 2 hr.ne'), sub_eq_zero]

/-- Unit determinant and the trace fix the entire spectator pencil. -/
theorem spectrum {a b c s : ℝ} (det : a*b-c^2=1) (tr : s*(a+b)=s^2+1)
    (z : ℝ) : (z*a-s)*(z*b-s)-(z*c)^2=(z-1)*(z-s^2) := by
  linear_combination z^2*det - z*tr

end Polar
