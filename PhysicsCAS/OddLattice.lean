module

public import PhysicsCAS.LeadingFields
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-! Positive half-shifted sums in five dimensions, with a real tilt.
Use an elementary product majorant instead of a volume estimate. -/
@[expose] public section
noncomputable section
namespace OddLattice
open WindingTrial ScaleOrbit LeadingFields Real
set_option maxHeartbeats 2100000

abbrev Index := ℤ × ℤ × ℤ × ℤ × ℤ
def half (i : ℤ) := (i:ℝ)+1/2
def grid (a : ℝ) (i : Index) : Mode :=
  ⟨half i.1,half i.2.1,half i.2.2.1-a*half i.2.2.2.1,half i.2.2.2.1,half i.2.2.2.2⟩

theorem least (i : ℤ) : 1/4 ≤ (half i)^2 := by
  rcases le_or_gt 0 i with p|p
  · have h : (0:ℝ) ≤ i := by exact_mod_cast p
    unfold half
    nlinarith
  · have h : (i:ℝ) ≤ -1 := by exact_mod_cast (show i ≤ -1 by omega)
    unfold half
    nlinarith

theorem nz (i : ℤ) : half i ≠ 0 := by
  intro e
  have h := least i
  rw [e] at h
  norm_num at h

def base (i : ℤ) := 1/(half i)^2

def major (i : Index) := base i.1*(base i.2.1*(base i.2.2.1*(base i.2.2.2.1*base i.2.2.2.2)))

theorem one : Summable base := by
  have h := (summable_one_div_int_pow.mpr (by decide : 1 < (2:ℕ))).comp_injective
    (show Function.Injective (fun i : ℤ => 2*i+1) by intro x y he; dsimp at he; omega)
  refine (h.mul_left 4).congr ?_
  intro i
  simp only [Function.comp_apply,base,half,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_one]
  rw [show 2*(i:ℝ)+1=2*((i:ℝ)+1/2) by ring,mul_pow]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem five : Summable major := by
  have b : 0 ≤ base := fun i => by change 0 ≤ 1/(half i)^2; positivity
  have c := one.mul_of_nonneg one b b
  have d := one.mul_of_nonneg c b (fun i => mul_nonneg (b _) (b _))
  have e := one.mul_of_nonneg d b (fun i => mul_nonneg (b _) (mul_nonneg (b _) (b _)))
  exact one.mul_of_nonneg e b
    (fun i => mul_nonneg (b _) (mul_nonneg (b _) (mul_nonneg (b _) (b _))))

def tilt (v : Point) (a : ℝ) := a-v.dw*v.W/v.F
def width (v : Point) (a : ℝ) := 2/v.F^2+2*(tilt v a)^2/v.W^2

theorem coordinate {x r u : ℝ} (hx : 0<x) (hr : (x*u)^2 ≤ r) : u^2 ≤ (1/x^2)*r := by
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  rwa [mul_comm,←mul_pow]

theorem fibre {v : Point} (h : Periods v) (a : ℝ) (i : Index) :
    half i.2.2.1 ^ 2 ≤ width v a * (block v (grid a i)).r := by
  let b := block v (grid a i)
  have hf := h.2.2.2.2.1
  have hw := h.2.2.2.2.2.1
  have hn : 0 ≤ b.N := by simp only [b,block]; positivity
  have ha : b.A^2 ≤ b.r := by unfold Block.r; linarith [sq_nonneg b.B]
  have hb : b.B^2 ≤ b.r := by unfold Block.r; linarith [sq_nonneg b.A]
  have id : half i.2.2.1 = b.A/v.F+tilt v a*(b.B/v.W) := by
    simp only [b,block,grid,tilt]
    field_simp
    ring
  have p := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2/v.F^2)
  have q := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*(tilt v a)^2/v.W^2)
  change _ ≤ width v a*b.r
  rw [id,width]
  simp only [div_eq_mul_inv,←inv_pow] at p q ⊢
  linarith [sq_nonneg (b.A*v.F⁻¹-tilt v a*(b.B*v.W⁻¹))]

end OddLattice
