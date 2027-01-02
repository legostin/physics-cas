module

public import PhysicsCAS.ProbeCounts

/-! The leading-order sample count is exactly optimal. For all
polynomials the bounds differ by at most d(d+1)/2 independently of ρ,
and coincide in a positive neighbourhood of zero. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace PolynomialProbe.Robust.Relative
open Set Real
variable {d q : ℕ} {ρ : ℝ} {f : ℝ → ℂ} {T : Set ℝ} {s : Finset ℝ}

/-- Only intended for nonnegative ρ below threshold. -/
def rounds (d : ℕ) (ρ : ℝ) :=
  ⌊2*arcsin ρ/(π-2*arcsin ρ*d)⌋₊+1

def count (d : ℕ) (ρ : ℝ) := d*rounds d ρ+1

theorem grid_iff (hd : 0<d) (pos : 0≤ρ) (small : ρ<threshold d) (q : ℕ) :
    2*arcsin ρ<q*sector (d*q+1) ↔ rounds d ρ≤q := by
  have gap := (below hd pos small).2.2.2
  have u := (lt_div_iff₀ (by positivity : (0:ℝ)<d)).mp gap
  have z := sub_pos.mpr u
  have ht := arcsin_nonneg.mpr pos
  unfold sector rounds
  rw [←mul_div_assoc,lt_div_iff₀ (by positivity),←Nat.lt_iff_add_one_le,
    Nat.floor_lt (by positivity),div_lt_iff₀ z]
  push_cast
  constructor <;> intro h <;> linarith only [h]

theorem quadraticRange (hd : 0<d) (pos : 0≤ρ) (small : ρ<threshold d) :
    count d ρ=d+1 ↔ ρ<threshold (d+1) := by
  have v : 1≤rounds d ρ := Nat.succ_pos _
  have eq : count d ρ=d+1 ↔ rounds d ρ≤1 := by
    unfold count
    rw [Nat.add_right_cancel_iff]
    constructor
    · intro h
      exact le_of_mul_le_mul_left (by rw [h,mul_one]) hd
    intro h
    rw [le_antisymm h v,mul_one]
  have u := lt_of_lt_of_le small (sin_le_one _)
  have z := (arcsin_lt_iff_lt_sin (show ρ∈Icc (-1:ℝ) 1 from ⟨by linarith,u.le⟩)
    (halfSector (Nat.succ_pos d)))
  rw [eq,←grid_iff hd pos small 1,threshold,←z,mul_one,Nat.cast_one,one_mul]
  constructor <;> intro h <;> linarith only [h]

theorem exactForm (hd : 0<d) (pos : 0≤ρ) (small : ρ<threshold d) (N : ℕ) :
    (∃ n : ℕ, 0<n ∧ n≤N ∧ ∃ z : Fin n → ℂ, stableForm d ρ z) ↔ count d ρ ≤ N := by
  rw [homogeneous hd pos small]
  constructor
  · rintro ⟨q,_,n,grid⟩
    exact le_trans (Nat.succ_le_succ (Nat.mul_le_mul_left _ ((grid_iff hd pos small q).mp grid))) n
  intro ok
  exact ⟨_,Nat.succ_pos _,ok,(grid_iff hd pos small _).mpr le_rfl⟩

theorem minimum (hd : 0<d) (pos : 0≤ρ) (h : resolves d ρ f s) :
    max (offset (d+1)) (count d ρ) ≤ s.card := by
  obtain ⟨small,l,q,_,n,g⟩ := lower hd pos h
  exact max_le l (le_trans (Nat.succ_le_succ (Nat.mul_le_mul_left _
    ((grid_iff hd pos small q).mp g))) n)

theorem maximum (path : Radial f T) (hd : 0<d) (pos : 0≤ρ) (small : ρ<threshold d) :
    ∃ s : Finset ℝ, ↑s ⊆ T ∧ s.card≤offset d+count d ρ ∧ resolves d ρ f s :=
  finiteBound path hd pos small ((grid_iff hd pos small _).mpr le_rfl)

theorem optimal (path : Radial f T) (hd : 0<d) (pos : 0≤ρ) (small : ρ<threshold (d+1)) :
    ∃ s : Finset ℝ, ↑s ⊆ T ∧ s.card=offset (d+1) ∧ resolves d ρ f s := by
  have le : threshold (d+1)≤threshold d :=
    strictMonoOn_sin.monotoneOn (halfSector (Nat.succ_pos _)) (halfSector hd)
      (by linarith only [mono_sector hd (Nat.le_succ d)])
  have good := small.trans_le le
  obtain ⟨s,l,b,h⟩ := maximum path hd pos good
  rw [(quadraticRange hd pos good).mpr small,show offset d+(d+1)=offset (d+1) from rfl] at b
  exact ⟨s,l,le_antisymm b (lowerRank pos h),h⟩

end PolynomialProbe.Robust.Relative
