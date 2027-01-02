module

public import PhysicsCAS.ProbeBudget
public import PhysicsCAS.ProbeSchedule
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds

/-! Short arithmetic certificates for a budget computed outside Lean.
All counts refer to independent Euclidean disks relative to the true
two-channel norm. The upper bound on the mixed test uses radial reach. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace PolynomialProbe.Robust.Relative
open Set Real
open scoped Nat

variable {d q L U M : ℕ} {ρ r x : ℝ}

def sinePart (k : ℕ) (x : ℝ) :=
  ∑ i ∈ Finset.range k, (-1:ℝ)^i * x^(2*i+1) / ↑((2*i+1)!)

theorem sinAbove (k : ℕ) (p : 0<r) (short : r≤1/2) (pos : 0<x)
    (low : x≤3.14159265358979323846*r) (check : ρ≤sinePart (2*k+2) x) :
    ρ<sin (π*r) := by
  have u := low.trans (mul_le_mul_of_nonneg_right pi_gt_d20.le p.le)
  have v := (mul_le_mul_of_nonneg_left short pi_pos.le).trans_eq (by ring : π*(1/2)=π/2)
  have a : -(π/2)≤x := by linarith only [pi_pos,pos]
  have t : sinePart (2*k+2) x < sin x :=
    Real.sum_lt_sin_of_pos pos (by exact ⟨k+1,by omega⟩) (by omega)
  exact check.trans_lt (t.trans_le
    (strictMonoOn_sin.monotoneOn ⟨a,u.trans v⟩ ⟨a.trans u,v⟩ u))

theorem sinBelow (k : ℕ) (p : 0<r)
    (high : 3.14159265358979323847*r≤x) (short : x≤3.14159265358979323846/2)
    (check : sinePart (2*k+1) x≤ρ) : sin (π*r)≤ρ := by
  have u := (mul_le_mul_of_nonneg_right pi_lt_d20.le p.le).trans high
  have v : x≤π/2 := by linarith only [short,pi_gt_d20]
  have q := mul_pos pi_pos p
  have a : -(π/2)≤π*r := by linarith only [pi_pos,q]
  have t : sin x < sinePart (2*k+1) x :=
    Real.sin_lt_sum_of_pos (q.trans_le u) (by exact ⟨k,rfl⟩)
  exact (strictMonoOn_sin.monotoneOn ⟨a,u.trans v⟩ ⟨a.trans u,v⟩ u).trans
    (t.le.trans check)

def gridAngle (d q : ℕ) : ℝ := (q:ℝ)/(2*((d*q+1:ℕ):ℝ))

theorem grid_test (hd : 0<d) (pos : 0≤ρ) (small : ρ<threshold d) (q : ℕ) :
    ρ<sin (π*gridAngle d q) ↔ rounds d ρ≤q := by
  have u : π*gridAngle d q=q*sector (d*q+1)/2 := by
    unfold gridAngle sector
    rw [div_mul_eq_div_div_swap]
    ring
  have a := (width (Nat.succ_pos (d*q))).1
  have b : q*sector (d*q+1) ≤ π := by
    have h : q≤d*q+1 := Nat.le_succ_of_le (by simpa using Nat.mul_le_mul_right q hd)
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast h) a.le).trans_eq
      (width (Nat.succ_pos _)).2
  have v : π*gridAngle d q∈Icc (-(π/2)) (π/2) := by
    rw [u]
    constructor
    · exact le_trans (by linarith only [pi_pos] : -(π/2)≤0) (by positivity)
    · linarith only [b]
  have le : ρ≤1 := small.le.trans (sin_le_one _)
  rw [←arcsin_lt_iff_lt_sin (show ρ∈Icc (-1:ℝ) 1 from ⟨by linarith,le⟩) v,
    ←grid_iff hd pos small,u]
  constructor <;> intro h <;> linarith only [h]

def Bounds (d : ℕ) (ρ : ℝ) (L U M : ℕ) :=
  (∀ (f : ℝ → ℂ) (s : Finset ℝ), resolves d ρ f s → L≤s.card) ∧
  (∀ (f : ℝ → ℂ) (T : Set ℝ), Radial f T →
    ∃ s : Finset ℝ, ↑s ⊆ T ∧ s.card≤U ∧ resolves d ρ f s) ∧
  (∀ N : ℕ, (∃ n : ℕ, 0<n ∧ n≤N ∧ ∃ z : Fin n → ℂ, stableForm d ρ z) ↔ M≤N)

theorem budget (hd : 0<d) (pos : 0≤ρ) (small : ρ<threshold d) (q : ℕ)
    (last : sin (π*gridAngle d q)≤ρ) (next : ρ<sin (π*gridAngle d (q+1)))
    (a : d*(q+1)+1=M) (b : max ((d+1)*(d+2)/2) M=L)
    (c : d*(d+1)/2+M=U) : Bounds d ρ L U M := by
  have ge := mt (grid_test hd pos small q).mpr last.not_gt
  have le := (grid_test hd pos small (q+1)).mp next
  have eq : count d ρ=M := by rw [count,le_antisymm le (Nat.lt_of_not_ge ge),a]
  have size (k : ℕ) : k*(k+1)/2=offset k := by rw [←offset_count]; omega
  rw [size] at c
  change max ((d+1)*(d+1+1)/2) M=L at b
  rw [size] at b
  rw [←b,←c,←eq]
  exact ⟨fun _ _ h => minimum hd pos h,fun _ _ path => maximum path hd pos small,
    exactForm hd pos small⟩

theorem blockedForm {α : Type} (hd : 0<d) (large : threshold d≤ρ) (z : α → ℂ) :
    ¬stableForm d ρ z := by
  choose i R err using (fun t => project hd (z t))
  intro h
  have vanish (t) : block (aliasLaw d) d (R t • line (i t))=0 := by
    rw [←alias_eq]
    exact line_zero hd _ _
  exact active hd (h _ _ (fun t => (err t).trans (mul_le_mul_of_nonneg_right
    large (norm_nonneg _))) vanish 1 hd)

def Aliases (d : ℕ) (ρ : ℝ) :=
  aliasLaw d d 1 ≠ 0 ∧
  (∀ f : ℝ → ℂ, ∃ y : ℝ → ℂ,
    ∀ t, ‖y t-f t‖≤ρ*‖f t‖ ∧ test (aliasLaw d) (d+1) (y t)=0) ∧
  (∀ (f : ℝ → ℂ) (s : Finset ℝ), ¬resolves d ρ f s) ∧
  (∀ (n : ℕ) (z : Fin n → ℂ), ¬stableForm d ρ z)

theorem failure (hd : 0<d) (large : threshold d≤ρ) : Aliases d ρ :=
  ⟨active hd,obstruction hd large,impossible hd large,fun _ => blockedForm hd large⟩

theorem threshold_eq (d : ℕ) : threshold d = sin (π*(1/(2*d:ℝ))) := by
  unfold threshold sector
  congr 1
  ring

theorem sin_order {a b : ℝ} (ha : 0≤a) (sa : a≤1/2) (hb : 0≤b) (sb : b≤1/2) :
    sin (π*a)<sin (π*b) ↔ a<b := by
  have v {x : ℝ} (p : 0≤x) (q : x≤1/2) : π*x ∈ Icc (-(π/2)) (π/2) :=
    ⟨le_trans (by linarith only [pi_pos] : -(π/2)≤0) (by positivity),
      (mul_le_mul_of_nonneg_left q pi_pos.le).trans_eq (by ring)⟩
  exact (strictMonoOn_sin.lt_iff_lt (v ha sa) (v hb sb)).trans (mul_lt_mul_iff_right₀ pi_pos)

theorem sixth : sin (π*((1:ℝ)/6))=1/2 := by
  rw [show π*((1:ℝ)/6)=π/6 by ring,Real.sin_pi_div_six]

theorem half : sin (π*((1:ℝ)/2))=1 := by
  rw [show π*((1:ℝ)/2)=π/2 by ring,Real.sin_pi_div_two]

theorem positive {a : ℝ} (p : 0<a) (q : a<1) : 0<sin (π*a) :=
  Real.sin_pos_of_pos_of_lt_pi (by positivity) (mul_lt_of_lt_one_right pi_pos q)

theorem nonnegative {a : ℝ} (p : 0≤a) (q : a≤1) : 0≤sin (π*a) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (mul_le_of_le_one_right pi_pos.le q)


end PolynomialProbe.Robust.Relative
