module

public import PhysicsCAS.FaceCriterion

/-! A global supporting linear form for the Epstein series in inverse
power coordinates. The weights do not depend on the target shape. -/
@[expose] public section
noncomputable section
namespace SupportPlane
open Real Finset Filter Topology MellinBox RadialSeries Rectangular FaceCriterion
set_option maxHeartbeats 1700000

variable {ι : Type*} [DecidableEq ι]

section Modes
variable [Fintype ι] [Nonempty ι]

def factor (b : ι → ℝ) (u : ℝ) {n : ℕ} (a : ι → Mode n) :=
  (1 / level (freq n) b a)^u
def share (b : ι → ℝ) {n : ℕ} (a : ι → Mode n) (i : ι) :=
  (freq n (a i) * exp (b i)) / level (freq n) b a

omit [DecidableEq ι] in
theorem split (b : ι → ℝ) {n : ℕ} (a : ι → Mode n) : ∑ i, share b a i = 1 := by
  have pr := MellinBox.positive _ (pos n) b a
  unfold share
  rw [←sum_div]
  exact div_self pr.ne'

omit [DecidableEq ι] in
theorem tangent (b c : ι → ℝ) {u : ℝ} (hu : 0 < u) {n : ℕ} (a : ι → Mode n) :
    factor c u a ≤ factor b u a * ∑ i, share b a i * exp (-u*(c i-b i)) := by
  let r := level (freq n) b a
  let t := level (freq n) c a
  have pr : 0 < r := MellinBox.positive _ (pos n) b a
  have pt : 0 < t := MellinBox.positive _ (pos n) c a
  have pn (i : ι) (_ : i ∈ (univ : Finset ι)) : 0 ≤ share b a i :=
    div_nonneg (mul_pos (pos _ _) (exp_pos _)).le pr.le
  have e : ∑ i, share b a i * exp (c i-b i) = t/r := by
    unfold t level
    rw [sum_div]
    apply sum_congr rfl
    intro i _
    unfold share
    rw [exp_sub]
    change freq n (a i) * exp (b i) / r * (exp (c i) / exp (b i)) = _
    field_simp
  have low := EscapeLaw.jensen univ _ (fun i => c i-b i) _ pn (split b a) le_rfl
  rw [e,←le_log_iff_exp_le (div_pos pt pr),log_div pt.ne' pr.ne'] at low
  have h : -u*(log t-log r) ≤ ∑ i, share b a i*(-u*(c i-b i)) := by
    refine le_trans (mul_le_mul_of_nonpos_left low (neg_nonpos.mpr hu.le)) ?_
    rw [mul_sum]
    exact sum_le_sum fun i _ => le_of_eq (by ring)
  have v := EscapeLaw.jensen univ _ _ _ pn (split b a) h
  have eq : factor c u a = factor b u a * exp (-u*(log t-log r)) := by
    change (1/t)^u = (1/r)^u * _
    rw [rpow_def_of_pos (by positivity),rpow_def_of_pos (by positivity),
      one_div,one_div,log_inv,log_inv,←exp_add]
    ring_nf
  rw [eq]
  exact mul_le_mul_of_nonneg_left v (rpow_nonneg (one_div_nonneg.mpr pr.le) _)

def price (b : ι → ℝ) (u : ℝ) (n : ℕ) (i : ι) :=
  ∑ a : ι → Mode n, factor b u a * share b a i * exp (u*b i)

theorem plane (b c : ι → ℝ) {u : ℝ} (hu : 0 < u) (n : ℕ) :
    box c u n ≤ ∑ i, price b u n i * exp (-u*c i) := by
  unfold price
  simp only [sum_mul]
  rw [sum_comm]
  unfold box series
  apply sum_le_sum
  intro a _
  refine le_trans (tangent b c hu a) ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => le_of_eq ?_
  rw [show -u*(c i-b i) = u*b i + -u*c i by ring,exp_add]
  ring

theorem contact (b : ι → ℝ) (u : ℝ) (n : ℕ) :
    ∑ i, price b u n i * exp (-u*b i) = box b u n := by
  unfold price
  simp only [sum_mul]
  rw [sum_comm]
  unfold box series
  refine sum_congr rfl fun a _ => ?_
  have eq (i : ι) : factor b u a * share b a i * exp (u*b i) * exp (-u*b i)
      = factor b u a * share b a i := by
    rw [mul_assoc,←exp_add,show u*b i + -u*b i = 0 by ring,exp_zero,mul_one]
  simp_rw [eq]
  rw [←mul_sum,split,mul_one]
  rfl

end Modes
end SupportPlane
