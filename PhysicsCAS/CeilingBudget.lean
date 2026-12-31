module

public import PhysicsCAS.ScaleCurvature
public import PhysicsCAS.WindingPressure

/-! Eliminate the overall scale using the bound on the winding pressure.
The remaining necessary condition is cubic in the positive costs. -/
@[expose] public section
noncomputable section
namespace CeilingBudget
open Dilation ScaleOrbit ScaleCurvature WindingTrial
set_option maxHeartbeats 1700000

def L (z : Terms) := z.l^2/4
def A (z : Terms) := z.a*(z.l-z.a)/4
def gap (z : Terms) := (z.a-z.l)^2/4
def Z (z : Terms) := z.C+7*z.energy-z.H

variable {z : Terms}

theorem restrictGap (hd : Domain z) (hm : OrbitMin z) (he : 0 ≤ z.energy) :
    0 ≤ gap z ∧ 3*gap z ≤ A z := by
  obtain ⟨lo,hi⟩ := stable hd hm he
  have a := (lt_div_iff₀ hd.2.1).mp lo
  have b := (div_lt_one hd.2.1).mp hi
  unfold A gap
  exact ⟨by positivity,by linarith [mul_pos (sub_pos.mpr a) (sub_pos.mpr b)]⟩

theorem limit (hd : Domain z) (hm : OrbitMin z) (hb : z.B=0) (he : 0<z.energy)
    (hw : |L z*z.w| ≤ allowance z) : Z z*R z ≤ A z^2+allowance z^2 := by
  obtain ⟨q,d,a,w⟩ := identities (stationary hm) hb
  obtain ⟨hg,ha⟩ := restrictGap hd hm he.le
  have hc := FluxBalance.radialCost hm
  have hp := hd.2.2.2.1
  have hh := hd.2.2.1
  have hl : 0<L z := by have := hd.2.1; unfold L; positivity
  have h₁ : 0 ≤ A z + gap z := by linarith
  have h₂ : A z + gap z ≤ allowance z := by
    change A z=z.Q+z.C+z.energy/2 at a
    unfold allowance
    linarith
  have eq : L z*gap z=(A z+gap z)^2 := by unfold L gap A; ring
  have h₃ : L z*gap z ≤ allowance z^2 := by
    rw [eq]
    exact pow_le_pow_left₀ h₁ h₂ _
  have h₄ : z.C-z.energy ≤ L z-R z := by
    have i : L z-R z = gap z+2*A z-z.C+z.energy := by unfold L R A gap; ring
    unfold A at i
    linarith
  have ce : 0 ≤ z.C-z.energy := by linarith
  have h₅ := mul_le_mul h₄ h₃ (mul_nonneg hl.le hg) (ce.trans h₄)
  have hr : 0 ≤ R z := by unfold R; linarith [sq_nonneg z.a]
  have h₆ : (L z*z.w)^2 ≤ allowance z^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hw 2
  have id : L z*((A z^2+allowance z^2)-Z z*R z) =
      (L z-R z)*allowance z^2-(z.C-z.energy)*(L z*gap z)+
      R z*(allowance z^2-(L z*z.w)^2) := by
    unfold L R A Z gap
    rw [←w]
    ring
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ hl
  rw [id]
  exact add_nonneg (sub_nonneg.mpr h₅) (mul_nonneg hr (sub_nonneg.mpr h₆))

theorem cubic (hd : Domain z) (hm : OrbitMin z) (hb : z.B=0) (he : 0<z.energy)
    (hw : |L z*z.w| ≤ allowance z) :
    Z z*K z^2-(A z^2+allowance z^2)*cost z ≤ 0 := by
  have hr : 0 < R z := by
    unfold R
    linarith [FluxBalance.radialCost hm,sq_nonneg z.a]
  have hk := ScaleCurvature.restriction hm hb hr
  have hz : 0 ≤ Z z := by
    unfold Z
    rw [←(identities (stationary hm) hb).2.2.2]
    positivity
  have ht := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hk) hr
  rw [sub_nonpos]
  calc
    _ ≤ Z z*(R z*cost z) := mul_le_mul_of_nonneg_left hk hz
    _ = Z z*R z*cost z := (mul_assoc ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (limit hd hm hb he hw) ht

end CeilingBudget
