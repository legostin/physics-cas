module

public import PhysicsCAS.Enclose

/-! Spatial aliases, a field redefinition and an exact energy of a two-field recurrence. -/
@[expose] public section
noncomputable section
namespace Waves

/-- Redistributing a local and a derivative coupling is invisible on one mode. -/
theorem aliasMode (a b q t : ℝ) : (a - t*q) + (b+t)*q = a+b*q := by ring

/-- The five-point stencil is L + s² L² / 12. Both sides multiplied by s². -/
theorem stencil (a b c d e : ℝ) :
    (2*c-b-d) + (2*(2*c-b-d) - (2*b-a-c) - (2*d-c-e))/12 =
    (a-16*b+30*c-16*d+e)/12 := by ring

/-- At fixed nonzero q the change of grid separates the two fourth-order terms. -/
theorem twoGrids {a b c d s t q : ℝ} (hq : q ≠ 0) (hst : s^2 ≠ t^2)
    (u : (a+b*s^2)*q^2 = (c+d*s^2)*q^2)
    (v : (a+b*t^2)*q^2 = (c+d*t^2)*q^2) : a=c ∧ b=d := by
  have r := mul_right_cancel₀ (pow_ne_zero 2 hq) u
  have w := mul_right_cancel₀ (pow_ne_zero 2 hq) v
  have hb : b=d := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hst)
    linear_combination r - w
  rw [hb] at r
  exact ⟨add_right_cancel r, hb⟩

/-- Two normalized readings of the same scalar cannot have disjoint error bands. -/
theorem separate {x y a b z : ℝ} (gap : x+a < y-b)
    (u : |z-x| ≤ a) (v : |z-y| ≤ b) : False := by
  apply (not_le.mpr gap)
  linear_combination (abs_le.mp u).2 + (abs_le.mp v).1

/-- Replace b by b-βh in the two acceleration equations. -/
theorem shear {q μ α β h b x y : ℝ}
    (u : x = -(q-μ)*h-α*b) (v : y = -q*b+β*x) :
    x = -(q+α*β-μ)*h-α*(b-β*h) ∧
    y-β*x = -β*q*h-q*(b-β*h) := by
  constructor
  · rw [u]; ring
  · rw [v]; ring

/-- A constant symmetric M making M [[1,0],[β,1]] symmetric must have M₂₂=0. -/
theorem mass {b c β : ℝ} (h : β ≠ 0) (u : b = b+c*β) : c=0 := by
  apply mul_right_cancel₀ h
  linear_combination -u

def energy (a b c r s t x y u v : ℝ) : ℝ :=
  a*(x-u)^2 + 2*b*(x-u)*(y-v) + c*(y-v)^2 + r*x*u+s*(x*v+y*u)+t*y*v

/-- M times second difference plus S times present state is zero.
Here S includes the squared time step. No definiteness is assumed. -/
theorem conserved {a b c r s t x y u v m n : ℝ}
    (h : a*(m-2*x+u)+b*(n-2*y+v) = -(r*x+s*y))
    (k : b*(m-2*x+u)+c*(n-2*y+v) = -(s*x+t*y)) :
    energy a b c r s t m n x y = energy a b c r s t x y u v := by
  unfold energy
  linear_combination (m-u)*h + (n-v)*k

end Waves
