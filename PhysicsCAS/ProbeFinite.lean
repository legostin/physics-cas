module

public import PhysicsCAS.ProbeDesign

/-! Guaranteed finite sample size at every radius below the critical
relative uncertainty. Observations in the statement are raw pairs. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace PolynomialProbe.Robust.Relative
open Set Real

variable {d q : ℕ} {s : Finset ℝ} {f : ℝ → ℂ} {T : Set ℝ} {ρ : ℝ}

def threshold (d : ℕ) := sin (sector d/2)

theorem halfSector (hd : 0<d) : sector d/2 ∈ Icc (-(π/2)) (π/2) := by
  have v : sector d ≤ π := by simpa [sector] using mono_sector (Nat.zero_lt_one) hd
  have u := (width hd).1
  constructor <;> linarith only [pi_pos,u,v]

theorem below (hd : 0<d) (pos : 0≤ρ) (small : ρ<threshold d) :
    0≤arcsin ρ ∧ arcsin ρ<π/2 ∧ sin (arcsin ρ)=ρ ∧ 2*arcsin ρ<sector d := by
  have lt := lt_of_lt_of_le small (sin_le_one _)
  have bound : -1≤ρ := by linarith
  have a := (arcsin_lt_iff_lt_sin ⟨bound,lt.le⟩ (halfSector hd)).mpr small
  exact ⟨arcsin_nonneg.mpr pos,arcsin_lt_pi_div_two.mpr lt,sin_arcsin bound lt.le,
    by linarith only [a]⟩

/-- No nonzero polynomial of total degree at most d vanishes on a
perturbed dataset. The noise bound concerns only sampled times. -/
def resolves (d : ℕ) (ρ : ℝ) (f : ℝ → ℂ) (s : Finset ℝ) :=
  ∀ p : Coeff, ∀ y : ℝ → ℂ, (∀ t∈s, ‖y t-f t‖≤ρ*‖f t‖) →
    (∀ t∈s, test p (d+1) (y t)=0) → ∀ k≤d, ∀ j≤k, p k j=0

theorem realize (pos : 0≤ρ) {x y : ℂ} (u : ‖y-x‖≤ρ*‖x‖) :
    ∃ e : ℂ, ‖e‖≤ρ ∧ noisy x e=y := by
  by_cases zero : x=0
  · rw [zero,norm_zero,mul_zero,sub_zero,norm_le_zero_iff] at u
    exact ⟨0,by simpa only [norm_zero] using pos,by simp [noisy,zero,u]⟩
  have h := norm_pos_iff.mpr zero
  refine ⟨‖x‖⁻¹ • (y-x),?_,by rw [noisy,smul_inv_smul₀ h.ne',add_sub_cancel]⟩
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr h).le,inv_mul_le_iff₀ h,mul_comm]
  exact u

theorem certify (pos : 0≤ρ) (ok : safe (d+1) ρ f s) : resolves d ρ f s := by
  intro p y bound zero k hk j hj
  have each (t : ℝ) : ∃ e : ℂ, ‖e‖≤ρ ∧ (t∈s → noisy (f t) e=y t) := by
    by_cases a : t∈s
    · obtain ⟨e,l,b⟩ := realize pos (bound t a)
      exact ⟨e,l,fun _ => b⟩
    exact ⟨0,by simpa only [norm_zero] using pos,fun h => (a h).elim⟩
  choose e he eq using each
  refine normalized (d:=d+1) (fun M hp => ok _ hp e he ?_) k (Nat.lt_succ_of_le hk) j hj
  intro t ht
  rw [test_rescale,eq t ht,zero t ht,zero_div]

theorem finiteBound (path : Radial f T) (hd : 0<d) (pos : 0≤ρ) (small : ρ<threshold d)
    (grid : 2*arcsin ρ<q*sector (d*q+1)) :
    ∃ s : Finset ℝ, ↑s ⊆ T ∧ s.card≤offset d+(d*q+1) ∧ resolves d ρ f s := by
  obtain ⟨ht,short,eq,gap⟩ := below hd pos small
  obtain ⟨s,l,b,v⟩ := design path hd ht short gap grid
  rw [eq] at v
  exact ⟨s,l,b,certify pos v⟩

theorem efficient (path : Radial f T) (hd : 0<d) (pos : 0≤ρ) (small : ρ<threshold d)
    (q : ℕ) (grid : π/(π-2*d*arcsin ρ) < (d:ℝ)*q+1) :
    ∃ s : Finset ℝ, ↑s ⊆ T ∧ s.card≤offset d+(d*q+1) ∧ resolves d ρ f s := by
  have gap := (below hd pos small).2.2.2
  have u := (lt_div_iff₀ (by positivity : (0:ℝ)<d)).mp gap
  have w := (div_lt_iff₀ (by linarith only [u] : 0<π-2*d*arcsin ρ)).mp grid
  have v : 2*arcsin ρ*((d:ℝ)*q+1)<q*π := by
    apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ)≤d)
    linarith only [w]
  refine finiteBound path hd pos small (q:=q) ?_
  unfold sector
  rw [←mul_div_assoc,lt_div_iff₀ (by positivity)]
  push_cast
  exact v

theorem finite (path : Radial f T) (hd : 0<d) (pos : 0≤ρ) (small : ρ<threshold d) :
    ∃ s : Finset ℝ, ↑s ⊆ T ∧ resolves d ρ f s := by
  obtain ⟨q,grid⟩ := mesh_data hd (below hd pos small).2.2.2
  obtain ⟨s,l,_,v⟩ := finiteBound path hd pos small grid
  exact ⟨s,l,v⟩

end PolynomialProbe.Robust.Relative
