module

public import PhysicsCAS.OddLattice

/-! No cutoff and no regularisation. The majorant is pointwise in the
geometry. No uniform derivative bounds are needed. -/
@[expose] public section
noncomputable section
namespace OddLattice
open WindingTrial ScaleOrbit LeadingFields Real
set_option maxHeartbeats 2600000

def product (i : Index) :=
  (half i.1)^2*(half i.2.1)^2*(half i.2.2.1)^2*(half i.2.2.2.1)^2*(half i.2.2.2.2)^2

def cost (v : Point) (a : ℝ) :=
  (1/v.U^2)*(1/v.V^2)*width v a*(1/v.W^2)*(1/v.Z^2)

variable {v : Point}

theorem linear (h : Periods v) (a : ℝ) (i : Index) :
    product i ≤ cost v a * (block v (grid a i)).r^5 ∧
    v.Z/2 ≤ √(block v (grid a i)).r := by
  let r := (block v (grid a i)).r
  have b := fibre h a i
  obtain ⟨_,_,hu,hv,_,hw,hz⟩ := h
  have e : r = (v.U*half i.1)^2+(v.V*half i.2.1)^2+(v.Z*half i.2.2.2.2)^2+
      (block v (grid a i)).A^2+(v.W*half i.2.2.2.1)^2 := rfl
  have u := sq_nonneg (v.U*half i.1)
  have y := sq_nonneg (v.V*half i.2.1)
  have z := sq_nonneg (v.Z*half i.2.2.2.2)
  have w := sq_nonneg (v.W*half i.2.2.2.1)
  have x := sq_nonneg (block v (grid a i)).A
  have hun : (v.U*half i.1)^2 ≤ r := by linarith
  have hvn : (v.V*half i.2.1)^2 ≤ r := by linarith
  have hwn : (v.W*half i.2.2.2.1)^2 ≤ r := by linarith
  have hzn : (v.Z*half i.2.2.2.2)^2 ≤ r := by linarith
  constructor
  · have a₁ := coordinate hu hun
    have a₂ := coordinate hv hvn
    have a₃ := coordinate hw hwn
    have a₄ := coordinate hz hzn
    have h₁ := mul_le_mul a₁ a₂ (sq_nonneg _) ((sq_nonneg _).trans a₁)
    have h₂ := mul_le_mul h₁ b (sq_nonneg _) (le_trans (by positivity) h₁)
    have h₃ := mul_le_mul h₂ a₃ (sq_nonneg _) (le_trans (by positivity) h₂)
    have h₄ := mul_le_mul h₃ a₄ (sq_nonneg _) (le_trans (by positivity) h₃)
    unfold product cost
    unfold r at h₄
    convert h₄ using 1
    ring
  · have g : (v.Z/2)^2 ≤ r := by
      linarith [mul_le_mul_of_nonneg_left (least i.2.2.2.2) (sq_nonneg v.Z)]
    simpa only [sqrt_sq (by positivity : 0 ≤ v.Z/2)] using sqrt_le_sqrt g

theorem converges (h : Periods v) (a : ℝ) :
    Summable (fun i => weight (block v (grid a i)).r) := by
  refine Summable.of_nonneg_of_le (fun i => by unfold weight; positivity) ?_
    (five.mul_left (cost v a * (2/v.Z)))
  intro i
  have hz := h.2.2.2.2.2.2
  obtain ⟨lo,hi⟩ := linear h a i
  let r := (block v (grid a i)).r
  have hp : 0<√r := lt_of_lt_of_le (by positivity : 0<v.Z/2) hi
  have hr : 0 ≤ r := (sqrt_pos.mp hp).le
  have hc : 0 ≤ cost v a := by unfold cost width; positivity
  have hm : major i = 1/product i := by
    unfold major base product
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have hj : 0<product i := by
    unfold product
    exact mul_pos (mul_pos (mul_pos (mul_pos (sq_pos_of_ne_zero (nz _))
      (sq_pos_of_ne_zero (nz _))) (sq_pos_of_ne_zero (nz _))) (sq_pos_of_ne_zero (nz _)))
      (sq_pos_of_ne_zero (nz _))
  have e : (√r)^11 = r^5*√r := by
    rw [show 11=2*5+1 by decide,pow_succ,pow_mul,sq_sqrt hr]
  rw [weight,hm,←mul_div_assoc,mul_one]
  apply (div_le_div_iff₀ (pow_pos hp 11) hj).mpr
  rw [one_mul,e]
  calc
    product i ≤ cost v a*r^5 := lo
    _ ≤ cost v a*r^5*(2/v.Z*√r) := le_mul_of_one_le_right (by positivity) (by
      rw [div_mul_eq_mul_div,le_div_iff₀ hz]
      change _ ≤ √r at hi
      linarith)
    _ = _ := by ring

end OddLattice
