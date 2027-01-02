module

public import PhysicsCAS.CopyRay

/-! Pointwise implications for any proposed decomposition, with no assumption
that an electromagnetic field realizing it exists along an entire spacetime. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
@[expose] public section
noncomputable section
namespace CopyBound
open CurvatureProbe Set

theorem normalized (a w : ℂ) (g : ℝ) (z : Vector3)
    (scale : w*(g:ℂ)^2=(16/3:ℂ)*a^2) :
    8 * I₂ (copy a z) = predicts w g z := by
  rw [square,predicts,mul_pow,←mul_assoc w,scale]
  ring

/-- K + iP = 8 ((E:E − H:H) + 2 i E:H) with a chosen orientation.
The conclusion is simultaneous for every decomposition on the same event. -/
def Balanced (f : ℝ → ℂ) (a : ℝ) :=
  ∀ b B : ℝ, b<0 → ∃ t ∈ Ioo (max a b) 0,
    (f t).re=0 ∧ 16*B < t^2*|(f t).im| ∧ ∀ u v c : ℝ, Gram u v c →
      f t = 8 * field u v c → u=v ∧ B < t^2*u

variable {f : ℝ → ℂ} {a : ℝ}

theorem balanced (hit : Hits f a Complex.I) : Balanced f a := by
  intro b B neg
  obtain ⟨t,ht,s,_,eq,big⟩ := hit b (16*B) neg
  have re : (f t).re=0 := by simp [eq,target,-Complex.ofReal_pow]
  have im : (f t).im=-(s^2) := by simp [eq,target,-Complex.ofReal_pow]
  refine ⟨t,ht,re,by rwa [im,abs_neg,abs_of_nonneg (sq_nonneg _)],?_⟩
  intro u v c g pair
  rw [pair] at re im
  norm_num [field] at re im
  have same : u=v := by linarith
  have h := g.cs
  rw [←same] at h
  have lo : -u ≤ c := by nlinarith [g.left]
  have q : s^2 ≤ 16*u := by linarith
  exact ⟨same,by nlinarith only [big,mul_le_mul_of_nonneg_left q (sq_nonneg t)]⟩

def Demands (f : ℝ → ℂ) (a : ℝ) :=
  Balanced f a ∧ ∀ w : ℂ, ‖w‖=1 → ∀ ρ : ℝ, 0≤ρ → ρ<1 →
    ∀ b B : ℝ, b<0 → ∃ t ∈ Ioo (max a b) 0,
    ∀ (m : ℂ) (g : ℝ), 0≤g → w*(g:ℂ)^2=(16/3:ℂ)*m^2 → ∀ z : Vector3,
    ‖8*I₂ (copy m z)-f t‖^2 ≤ ρ^2*‖f t‖^2 →
    B < t^2*(g*electric z)^2 ∧ B < t^2*(g*magnetic z)^2

theorem demands (trig : ∀ v : ℂ, ‖v‖=1 → Trigger (turn v f) a) : Demands f a := by
  have all (w : ℂ) (hw : ‖w‖=1) := from_trigger hw (trig (w*Complex.I) (by simp [hw]))
  refine ⟨balanced (all _ Complex.norm_I),?_⟩
  intro w hw ρ lo hi b B neg
  obtain ⟨r,⟨hr,cost⟩,_⟩ := parameter lo hi.le
  have pos : 0<r := by
    by_contra! bad
    rw [le_antisymm bad hr.1,budget] at cost
    nlinarith
  obtain ⟨t,ht,h⟩ := bursts hw (all w hw) pos hr.2 b B neg
  refine ⟨t,ht,?_⟩
  intro m g hg scale z e
  rw [normalized _ _ _ _ scale] at e
  apply h g hg z
  rwa [within,cost]

end CopyBound
