-- Identifiability of linear scalar response on scalar-free electrovacua.
-- The tensor trace and decoupling hypotheses are supplied externally.
import PhysicsCAS

noncomputable section
namespace Response

def traceEq (d l R F : ℝ) : Prop :=
  2 * (d - 2) * R = 4 * d * l + (d - 4) * F

def shift (m c a R F : ℝ) := m + c * R + a * F / 2

theorem reduce (d l m c a R F : ℝ) (t : traceEq d l R F) :
    2 * (d - 2) * shift m c a R F =
      (2 * (d - 2) * m + 4 * d * l * c) + ((d - 2) * a + (d - 4) * c) * F := by
  unfold traceEq at t
  unfold shift
  linear_combination c * t

-- m, c, a are differences of the three quadratic couplings.
-- F and G denote two values of F_{ij} F^{ij}.
theorem identifiable (d l m c a R S F G : ℝ)
    (hd : d ≠ 2) (hf : F ≠ G) (t : traceEq d l R F) (u : traceEq d l S G) :
    (shift m c a R F = 0 ∧ shift m c a S G = 0) ↔
    (2 * (d - 2) * m + 4 * d * l * c = 0 ∧ (d - 2) * a + (d - 4) * c = 0) := by
  have p := reduce d l m c a R F t
  have q := reduce d l m c a S G u
  constructor
  · rintro ⟨hp, hq⟩
    rw [hp] at p
    rw [hq] at q
    have e : ((d - 2) * a + (d - 4) * c) * (F - G) = 0 := by
      linear_combination q - p
    have h := (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr hf)
    exact ⟨by rw [h] at p; simpa using p.symm, h⟩
  · rintro ⟨hx, hy⟩
    have nz : 2 * (d - 2) ≠ 0 := mul_ne_zero (by norm_num) (sub_ne_zero.mpr hd)
    rw [hx, hy, zero_mul, add_zero] at p q
    exact ⟨(mul_eq_zero.mp p).resolve_left nz, (mul_eq_zero.mp q).resolve_left nz⟩

end Response
#print axioms Response.identifiable
