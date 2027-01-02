module

public import PhysicsCAS.CopyFrobenius

/-! Both competitors attaining the lower bound, for arbitrary complex phases. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
@[expose] public section
noncomputable section
namespace CopyBound.Nearest
open Wave Set
open scoped ComplexConjugate
open Complex (I)

def phase (x : ℂ) := x / ↑‖x‖

theorem phase_unit {z : ℂ} (h : z≠0) : ‖phase z‖=1 := by
  rw [phase,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_norm,div_self (norm_ne_zero_iff.mpr h)]

theorem phase_mul (z : ℂ) : phase z * ↑‖z‖ = z := by
  by_cases p : z=0
  · simp [p,phase]
  exact div_mul_cancel₀ _ (by exact_mod_cast (norm_ne_zero_iff.mpr p : ‖z‖≠0))

theorem phase_conj {z : ℂ} (h : z≠0) : conj z * phase z= ↑‖z‖ := by
  rw [phase,←mul_div_assoc,Complex.conj_mul']
  have nz : (‖z‖:ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.mpr h : ‖z‖≠0)
  field_simp

def spin (d n : ℂ) (r : ℝ) := -↑r * phase d * conj (phase n)

def transverseVec (s : ℂ) : Vector3 := ![0,(1+s)/2,I*(1-s)/2]

theorem transverse_left (s : ℂ) : left (transverseVec s)=1 := by
  simp [left,transverseVec]
  ring_nf
  simp [Complex.I_sq]
  ring

theorem transverse_right (s : ℂ) : right (transverseVec s)=s := by
  simp [right,transverseVec]
  ring_nf
  simp [Complex.I_sq]
  ring

variable {d n : ℂ} {r : ℝ}

theorem spin_norm (hd : d≠0) (hn : n≠0) (hr : 0≤r) : ‖spin d n r‖=r := by
  simp [spin,phase_unit hd,phase_unit hn,abs_of_nonneg hr]

theorem candidate_size {s : ℂ} (p : ‖s‖=r) (a : ℂ) :
    power (copy a (transverseVec s)) = ‖a‖^2*(width r/12) := by
  rw [power_copy,size_eq,dot_eq,transverse_left,transverse_right]
  rw [show transverseVec s 0 = 0 from rfl,zero_pow (by decide),zero_add,one_mul,norm_zero,
      norm_one,p,width]
  ring

theorem aligned_phase (hd : d≠0) (hn : n≠0) (r A : ℝ) :
    (pairing (family d n) (copy (↑A*phase n) (transverseVec (spin d n r)))).re =
      A*(‖d‖*r+‖n‖) := by
  rw [pairing_copy,transverse_left,transverse_right,show transverseVec (spin d n r) 0 = 0 from rfl,
    spin]
  have h : phase n * conj (phase n)=1 := by rw [Complex.mul_conj',phase_unit hn]; simp
  rw [show (A:ℂ)*phase n*(conj d*(2*0^2-1*(-↑r*phase d*conj (phase n)))+conj n*1^2) =
      A*((conj d*phase d)*r*(phase n*conj (phase n))+conj n*phase n) by ring,
    phase_conj hd,phase_conj hn,h]
  simp

def tilted (d n : ℂ) (r : ℝ) : Tensor :=
  copy (↑(amplitude ‖d‖ ‖n‖ r) * phase n) (transverseVec (spin d n r))

theorem tilted_gain (hd : d≠0) (hn : n≠0) (hr : 0≤r) :
    power (family d n - tilted d n r) =
      6*‖d‖^2 + 4*‖n‖^2 - score ‖d‖ ‖n‖ r := by
  rw [tilted,residual,power_family,candidate_size (spin_norm hd hn hr),aligned_phase hd hn,
      norm_mul,phase_unit hn,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have p := (wide r).ne'
  unfold amplitude score
  field_simp
  ring

theorem axial_gain (d n : ℂ) : power (family d n - family d 0) = 4*‖n‖^2 := by
  rw [show family d n - family d 0 = family 0 n by simp [family],power_family]
  simp

theorem fits_copy (a : ℂ) (z : Vector3) : Fits (copy a z) := by
  by_cases h : a=0
  · rw [h]
    refine ⟨1,0,one_ne_zero,?_⟩
    ext i j : 1
    simp [copy,shift,dot,line]
  exact ⟨a,z,h,rfl⟩

theorem exact_distance (hd : d≠0) (hn : n≠0) (hr : 0<r) (h : tilt ‖d‖ ‖n‖ r=0) :
    IsLeast {x : ℝ | ∃ Q : Tensor, Fits Q ∧ power (family d n-Q)=x}
      (errorSq ‖d‖ ‖n‖ r) := by
  constructor
  · rcases le_total (score ‖d‖ ‖n‖ r) (6*‖d‖^2) with q|q
    · refine ⟨family d 0,(single _ _).mpr (Or.inr rfl),?_⟩
      rw [axial_gain,errorSq,best,max_eq_left q]
      ring
    · exact ⟨tilted d n r,fits_copy _ _,by rw [tilted_gain hd hn hr.le,
          errorSq,best,max_eq_right q]⟩
  · rintro x ⟨Q,⟨a,z,_,rfl⟩,rfl⟩
    exact bound d n (norm_pos_iff.mpr hd) hr h a z

theorem possible (hd : d≠0) (hn : n≠0) (hr : 0<r) (h : tilt ‖d‖ ‖n‖ r=0) (e : ℝ) :
    (∃ Q : Tensor, Fits Q ∧ power (family d n-Q) ≤ e) ↔ errorSq ‖d‖ ‖n‖ r ≤ e := by
  have q := exact_distance hd hn hr h
  obtain ⟨P,fit,eq⟩ := q.1
  exact ⟨fun ⟨Q,f,l⟩ => (q.2 ⟨Q,f,rfl⟩).trans l,fun l => ⟨P,fit,eq.le.trans l⟩⟩

end CopyBound.Nearest
