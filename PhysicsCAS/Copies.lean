module

public import PhysicsCAS.CopyWindow
public import PhysicsCAS.CopySignal
public import PhysicsCAS.CopyCubic

/-! Short certificates for field, tensor and calibrated wave experiments. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace CopyBound

variable {Q : Tensor} {k r s L U l u ε : ℝ}

theorem root_nonzero {x y p : ℂ} (a : I₂ Q=x) (b : I₃ Q=y) (n : x≠0)
    (h : p*x=y) : root Q=p := by
  rw [root,a,b]
  exact (div_eq_iff n).mpr h.symm

theorem root_zero (h : I₂ Q=0) : root Q=0 := by rw [root,h,div_zero]

theorem rejects_minor (p : ℂ) (i j a : Fin 3) (h : root Q=p)
    (bad : (Q+p•(1:Tensor)) i j * (Q+p•(1:Tensor)) a a ≠
      (Q+p•(1:Tensor)) i a * (Q+p•(1:Tensor)) j a) :
    ¬ Fits Q := fun f => bad (by rw [←h]; exact minors f i j a)

/-- An exact lower guarantee and an admissible witness limiting how much
larger any universal guarantee could be. The errors are relative to s². -/
def FieldBounds (s ε L U : ℝ) :=
  (∀ x y c : ℝ, Gram x y c → loss s (x-y) (2*c) ≤ ε^2*s^4 → L≤x ∧ L≤y) ∧
    ∃ x y c : ℝ, Gram x y c ∧ loss s (x-y) (2*c) ≤ ε^2*s^4 ∧ y≤U

theorem field_window (hs : 0<s) (hl : 0≤l) (order : l≤u) (hu : u≤1)
    (paid : budget u ≤ ε^2) (safe : ε^2 ≤ budget l)
    (lower : L≤floorAt l*s) (upper : floorAt u*s ≤ U) : FieldBounds s ε L U := by
  constructor
  · intro x y c g fit
    exact (sharp hs hl (order.trans hu) L).mpr lower x y c g
      (fit.trans (mul_le_mul_of_nonneg_right safe (by positivity)))
  obtain ⟨e,b,_,_,eq,_,fit⟩ := attain hs.le (hl.trans order) hu
  exact ⟨_,_,_,(aligned s e b).1,fit.le.trans
    (mul_le_mul_of_nonneg_right paid (by positivity)),eq.le.trans upper⟩

namespace Nearest

def Feasible (Q : Tensor) (k : ℝ) := ∃ P : Tensor, Fits P ∧ power (Q-P)≤k

theorem Minimum.accept (m : Minimum Q L U) (h : U≤k) : Feasible Q k := by
  obtain ⟨P,f,y⟩ := m.2
  exact ⟨P,f,y.trans h⟩

theorem Minimum.reject (m : Minimum Q L U) (h : k<L) : ¬ Feasible Q k := by
  rintro ⟨P,f,y⟩
  exact h.not_ge ((m.1 P f).trans y)

theorem Minimum.relax (m : Minimum Q l u) (x : L≤l) (y : u≤U) : Minimum Q L U := by
  obtain ⟨P,f,z⟩ := m.2
  exact ⟨fun R g => x.trans (m.1 R g), P,f,z.trans y⟩

theorem perfect (h : Fits Q) : Minimum Q 0 0 := by
  refine ⟨fun _ _ => nonneg _,Q,h,?_⟩
  simp [power]

end Nearest
end CopyBound
