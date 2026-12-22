module

public import PhysicsCAS.Layered

/-! Polarization and continuous interpolation of feasible normalized models. -/
@[expose] public section
noncomputable section
namespace Portals

def form (a b c x y : ℝ) := a*x^2 + 2*b*x*y + c*y^2
def cross (a b c x y u v : ℝ) := a*x*u + b*(x*v+y*u) + c*y*v

theorem polar (a b c x y u v p q : ℝ) :
    form a b c (p*x+q*u) (p*y+q*v) =
      p^2*form a b c x y + 2*p*q*cross a b c x y u v + q^2*form a b c u v := by
  unfold form cross
  ring

theorem weights (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ p^2 ∧ 0 ≤ 2*p*q ∧ 0 ≤ q^2 ∧ (2*p*q)^2 = 4*p^2*q^2 := by
  exact ⟨sq_nonneg _, mul_nonneg (mul_nonneg (by norm_num) hp) hq, sq_nonneg _, by ring⟩

def blend (l m r a b c t : ℝ) := (1-t)^2*l*a + 2*(1-t)*t*m*b + t^2*r*c

theorem row {l m r a b c t : ℝ} (hl : 0 < l) (hm : 0 < m) (hr : 0 < r)
    (ha : a ≤ 0) (hb : b ≤ 0) (hc : c ≤ 0) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    blend l m r a b c t ≤ 0 := by
  obtain ⟨hx,hy,hz,_⟩ := weights (1-t) t (sub_nonneg.mpr ht.2) ht.1
  exact add_nonpos (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hx hl.le) ha)
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hy hm.le) hb))
    (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hz hr.le) hc)

theorem bridge {l m r a b c w : ℝ} (hl : 0 < l) (hm : 0 < m) (hr : 0 < r)
    (ha : a ≤ w) (hc : w ≤ c) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, 0 < blend l m r 1 1 1 t ∧
      blend l m r a b c t = w * blend l m r 1 1 1 t := by
  let f (t : ℝ) := blend l m r a b c t - w * blend l m r 1 1 1 t
  have h : Continuous f := by unfold f blend; fun_prop
  have e : (0:ℝ) ∈ Set.Icc (f 0) (f 1) := by
    constructor
    · simpa [f,blend,mul_comm] using sub_nonpos.mpr (mul_le_mul_of_nonneg_left ha hl.le)
    · simpa [f,blend,mul_comm] using sub_nonneg.mpr (mul_le_mul_of_nonneg_left hc hr.le)
  obtain ⟨t,ht,hf⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) h.continuousOn e
  refine ⟨t,ht,?_,sub_eq_zero.mp hf⟩
  have h₁ := ht.1
  have h₂ := sub_nonneg.mpr ht.2
  rcases h₁.eq_or_lt with h0|h0
  · subst t
    simpa [blend] using hl
  simp only [blend,mul_one]
  exact add_pos_of_nonneg_of_pos
    (add_nonneg (mul_nonneg (sq_nonneg _) hl.le)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h₂) h₁) hm.le))
    (mul_pos (pow_pos h0 _) hr)

end Portals
