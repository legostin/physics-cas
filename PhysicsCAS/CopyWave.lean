module

public import PhysicsCAS.CopyPivot
import Mathlib.Tactic.FinCases

/-! A family where every trace of every power misses a null summand.
A one-field square and a sum of two squares need different tests. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
@[expose] public section
noncomputable section
namespace CopyBound.Wave

open Matrix
open Complex (I)

def axis : Vector3 := ![1,0,0]
def nullVec : Vector3 := ![0,1,I]
def base : Tensor := !![2,0,0;0,-1,0;0,0,-1]
def wave : Tensor := !![0,0,0;0,1,I;0,I,-1]
def family (d n : ℂ) := d • base + n • wave

theorem split (d n : ℂ) : family d n=copy (3*d) axis + copy n nullVec := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [family,copy,line,shift,dot,axis,nullVec,base,wave,
      Fin.sum_univ_succ,Complex.I_sq]
  ring

theorem nil : wave*wave=0 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [wave,Matrix.mul_apply,Fin.sum_univ_succ,Complex.I_mul_I]

theorem relation : base*wave= -wave := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [base,wave,Matrix.mul_apply,Fin.sum_univ_succ]

theorem exchange : wave*base= -wave := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [base,wave,Matrix.mul_apply,Fin.sum_univ_succ]

theorem traceless : wave.trace = 0 := by
  simp [wave,Matrix.trace,Fin.sum_univ_succ]

theorem weighted (d n : ℂ) (k : ℕ) :
    (family d n)^k * wave = (-d)^k • wave := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Matrix.mul_assoc,
      show family d n * wave = -d • wave by
        rw [family,add_mul,Matrix.smul_mul,Matrix.smul_mul,nil,relation]
        simp,Matrix.mul_smul,ih,smul_smul,←pow_succ']

theorem correction (d n : ℂ) (k : ℕ) :
    ∃ c : ℂ, family d n ^ k = family d 0 ^ k + c • wave := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨c,eq⟩ := ih
    refine ⟨n*(-d)^k - c*d,?_⟩
    rw [pow_succ,pow_succ,eq,show family d n=family d 0+n•wave by simp [family]]
    rw [add_mul,mul_add,mul_add,Matrix.mul_smul,weighted,Matrix.smul_mul,
      Matrix.mul_smul,Matrix.smul_mul,nil]
    simp only [family,zero_smul,add_zero,Matrix.mul_smul,exchange,smul_neg,
      smul_zero,smul_smul,sub_smul]
    abel

/-- The equality includes arbitrary complex amplitudes and every power. -/
theorem invisible (d n : ℂ) (k : ℕ) :
    ((family d n)^k).trace = ((family d 0)^k).trace := by
  obtain ⟨c,eq⟩ := correction d n k
  rw [eq,trace_add,trace_smul,traceless,smul_zero,add_zero]

theorem core (d : ℂ) : family d 0=copy (3*d) axis := by
  rw [split]
  simp [copy,shift]

theorem centre (d n : ℂ) : root (family d n)=d := by
  have h₂ : I₂ (family d n) = I₂ (family d 0) := by
    simpa only [I₂,sq] using invisible d n 2
  have h₃ : I₃ (family d n) = I₃ (family d 0) := by
    simpa only [I₃,pow_succ,pow_zero,one_mul] using invisible d n 3
  rw [root,h₂,h₃,←root,core,recover]
  simp [shift,dot,axis,Fin.sum_univ_succ]

/-- A single nonzero minor detects the two summands. -/
theorem single (d n : ℂ) : Fits (family d n) ↔ d=0 ∨ n=0 := by
  constructor
  · intro f
    have h := minors f 1 1 0
    rw [lifted,centre] at h
    simp [family,base,wave] at h
    rcases h with a | b
    · exact Or.inr a
    left
    linear_combination (1/3 : ℂ) * b
  · rintro (rfl|rfl)
    · by_cases p : n=0
      · rw [p]
        refine ⟨1,0,one_ne_zero,?_⟩
        ext i j : 1
        simp [family,copy,shift,dot,line]
      refine ⟨n,nullVec,p,?_⟩
      rw [split]
      simp [copy,shift]
    by_cases p : d=0
    · rw [p]
      refine ⟨1,0,one_ne_zero,?_⟩
      ext i j : 1
      simp [family,copy,shift,dot,line]
    exact ⟨3*d,axis,mul_ne_zero (by norm_num) p,core d⟩

end CopyBound.Wave
