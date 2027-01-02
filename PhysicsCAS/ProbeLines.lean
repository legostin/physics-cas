module

public import PhysicsCAS.ProbeMinimal
public import Mathlib.Data.Fin.SuccPred

/-! A binary homogeneous form of degree d has at most d distinct real
projective zeros unless all its coefficients vanish. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace PolynomialProbe.Robust
open Polynomial

variable {d : ℕ} {p : Coeff} {z : ℂ}

def transverse (u v : ℂ) := u.im*v.re ≠ v.im*u.re

def affinePart (p : Coeff) (d : ℕ) :=
  slice d (fun k => C (p d k)) 0

theorem coeffPart (p : Coeff) (d j : ℕ) :
    (affinePart p d).coeff j=if j≤d then p d j else 0 := by
  simp only [affinePart,coeffSlice,eval_C]

theorem atSlope (zero : block p d z=0) (h : z.re≠0) :
    (affinePart p d).eval (z.im/z.re)=0 := by
  have v : z.re⁻¹ • z = (⟨1,z.im/z.re⟩ : ℂ) := by
    apply Complex.ext <;> simp [h,div_eq_inv_mul]
  have u := homogeneity p d z z.re⁻¹
  rw [zero,mul_zero,v] at u
  change read d (fun k => C (p d k)) 0 (z.im/z.re)=0
  simpa only [block,expand,eval_C,one_pow,mul_one] using u

theorem vertical (zero : block p d z=0) (h : z.re=0) (nz : z≠0) : p d d=0 := by
  have hi : z.im ≠ 0 := fun e => nz (Complex.ext h e)
  unfold block at zero
  rw [Finset.sum_range_succ,Finset.sum_eq_zero (s:=Finset.range d)] at zero
  · simpa [hi] using zero
  intro i hi
  have q := Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi)
  rw [h,zero_pow q,mul_zero,zero_mul]

theorem lines {m : ℕ} (v : Fin m → ℂ)
    (good : ∀ i, (v i).re ≠ 0)
    (sep : ∀ i j, i≠j → transverse (v i) (v j))
    (zero : ∀ i, block p d (v i)=0)
    (bound : (affinePart p d).natDegree < m) : affinePart p d=0 := by
  let slope := fun i => (v i).im/(v i).re
  have inj : Function.Injective slope := by
    intro i j h
    by_contra u
    exact sep i j u ((div_eq_div_iff (good i) (good j)).mp h)
  exact eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ inj
    (fun i => atSlope (zero i) (good i)) (by rw [Fintype.card_fin]; exact bound)

theorem projective (hd : 0<d) (v : Fin (d+1) → ℂ) (nz : ∀ i, v i≠0)
    (sep : ∀ i j, i≠j → transverse (v i) (v j)) (zero : ∀ i, block p d (v i)=0) :
    ∀ j ≤ d, p d j=0 := by
  suffices a : affinePart p d=0 by
    intro j hj
    simpa only [coeffPart,ite_eq_left hj,coeff_zero] using
      congrArg (fun f : ℝ[X] => f.coeff j) a
  by_cases vert : ∃ i, (v i).re=0
  · obtain ⟨i,h⟩ := vert
    have miss : ∀ j, (v (i.succAbove j)).re≠0 := by
      intro j e
      exact sep _ _ (i.succAbove_ne j) (by rw [e,h,mul_zero,mul_zero])
    apply lines (v ∘ i.succAbove) miss
      (fun _ _ u => sep _ _ (Fin.succAbove_right_injective.ne u)) (fun _ => zero _)
    refine lt_of_le_of_lt (b:=d-1) (natDegree_le_iff_coeff_eq_zero.mpr ?_) (by omega)
    intro j hj
    rw [coeffPart]
    split
    · obtain rfl : j=d := by omega
      exact vertical (zero i) h (nz i)
    · rfl
  push Not at vert
  apply lines v vert sep zero
  refine Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.mpr ?_)
  intro j hj
  rw [coeffPart,ite_eq_right hj.not_ge]

end PolynomialProbe.Robust
