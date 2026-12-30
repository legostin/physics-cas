module

public import PhysicsCAS.MellinBox
public import Mathlib.Analysis.PSeries
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! Convergence of symmetric boxes with one sign and one positive index per active axis. -/
@[expose] public section
noncomputable section
namespace RadialSeries
open Finset Real MellinBox Filter Topology
set_option maxHeartbeats 2300000

abbrev Mode (n : ℕ) := Fin n × Bool
def freq (n : ℕ) (i : Mode n) : ℝ := ((i.1.val+1:ℕ):ℝ)^2

theorem pos (n : ℕ) (i : Mode n) : 0 < freq n i := by
  unfold freq
  positivity

def pSeries (w : ℝ) := 2 * ∑' j : ℕ, ((j+1:ℕ):ℝ)^(2*w)

/-- The signs are independent. The frequency range is 1 through n. -/
theorem uniform (n : ℕ) {w : ℝ} (hw : 2*w < -1) :
    ∑ j, freq n j ^ w ≤ pSeries w := by
  let f (j : ℕ) := ((j+1:ℕ):ℝ)^(2*w)
  have hs : Summable f :=
    (Real.summable_nat_rpow.mpr hw).comp_injective Nat.succ_injective
  have e (i : Fin n) (b : Bool) : freq n (i,b) ^ w = f i.val := by
    unfold freq f
    rw [←Real.rpow_natCast_mul (by positivity)]
    norm_num
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,e,←two_mul,←mul_sum,pSeries]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Fin.sum_univ_eq_sum_range f]
  exact hs.sum_le_tsum _ (fun i _ => by dsimp [f]; positivity)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def box (b : ι → ℝ) (u : ℝ) (n : ℕ) := series (freq n) u b
def total (b : ι → ℝ) (u : ℝ) := ⨆ n, box b u n

theorem monotone [Nonempty ι] (b : ι → ℝ) (u : ℝ) : Monotone (box b u) := by
  intro n m h
  let e : (ι → Mode n) ↪ (ι → Mode m) :=
    ⟨fun a i => (Fin.castLE h (a i).1,(a i).2),by
      intro a c eq
      funext i
      have g := congrFun eq i
      exact Prod.ext (Fin.ext (congrArg (fun t => t.1.val) g))
        (congrArg (fun t : Mode m => t.2) g)⟩
  unfold box series
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.map e))
    (fun a _ _ => Real.rpow_nonneg (one_div_nonneg.mpr (positive _ (pos m) b a).le) _))
  rw [sum_map]
  exact le_of_eq rfl

theorem bound [Nonempty ι] (b : ι → ℝ) {u : ℝ} (hu : Fintype.card ι < 2*u) :
    BddAbove (Set.range (box b u)) := by
  let w := -u/(Fintype.card ι:ℝ)
  have hp : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos
  have hw : 2*w < -1 := by unfold w; rw [←mul_div_assoc,div_lt_iff₀ hp]; linarith
  have hw' : w < 0 := by linarith
  refine ⟨∏ i, pSeries w * exp (b i)^w,?_⟩
  rintro _ ⟨n,rfl⟩
  let z (i : ι) (j : Mode n) := (freq n j * exp (b i)) ^ w
  have zp (i : ι) (j : Mode n) : 0 ≤ z i j :=
    Real.rpow_nonneg (mul_pos (pos _ _) (exp_pos _)).le _
  calc
    _ ≤ ∑ a : ι → Mode n, ∏ i, z i (a i) := by
      unfold box series
      apply sum_le_sum
      intro a _
      let r := level (freq n) b a
      have hr : 0 < r := positive _ (pos n) _ _
      have eq : (1/r)^u = ∏ _ : ι, r^w := by
        rw [prod_const,card_univ,←Real.rpow_mul_natCast hr.le,one_div,
            Real.inv_rpow hr.le,←Real.rpow_neg hr.le,show w*Fintype.card ι = -u from
            div_mul_cancel₀ _ hp.ne']
      rw [eq]
      refine prod_le_prod₀ (fun _ _ => Real.rpow_nonneg hr.le _) ?_
      intro i _
      have le : freq n (a i)*exp (b i) ≤ r :=
        single_le_sum (f:=fun j => freq n (a j)*exp (b j))
          (fun j _ => (mul_pos (pos n _) (exp_pos _)).le) (mem_univ i)
      exact rpow_le_rpow_of_nonpos (mul_pos (pos n _) (exp_pos _)) le hw'.le
    _ = ∏ i, ∑ j : Mode n, z i j := (Fintype.prod_sum (κ:=fun _ : ι => Mode n) z).symm
    _ ≤ _ := by
      refine prod_le_prod₀ (fun i _ => sum_nonneg fun j _ => zp i j) ?_
      intro i _
      have e (j : Mode n) : z i j = freq n j ^ w * exp (b i)^w :=
        Real.mul_rpow (pos n j).le (exp_pos _).le
      simp only [e,←sum_mul]
      exact mul_le_mul_of_nonneg_right (uniform n hw) (by positivity)

theorem convergence [Nonempty ι] (b : ι → ℝ) {u : ℝ} (hu : Fintype.card ι < 2*u) :
    Tendsto (box b u) atTop (𝓝 (total b u)) :=
  tendsto_atTop_ciSup (monotone b u) (bound b hu)

end RadialSeries
