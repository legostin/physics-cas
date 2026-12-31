module

public import PhysicsCAS.FluxBalance

/-! The response to m ↦ t m, n ↦ n / t, G ↦ G / t, at t = 1.
The winding term is arbitrary and has no explicit dependence on these
fluxes or on the two varied shears and the wall amplitude. -/
@[expose] public section
noncomputable section
namespace FluxBalance
open Dilation ScaleOrbit
set_option maxHeartbeats 1500000

def State.pressure (s : State) := s.k*s.G*s.T/2
def State.drift (s : State) := (-s.u*s.p+s.v*s.q)/2-s.pressure

variable {s : State}

/-- Complete the square in a, using the radial identity even at negative
energy. All costs are in units of the unnormalised bracket. -/
theorem budget (hs : Balanced s) :
    7*s.l^2/120 - (s.terms.Q+13*s.terms.C/14) =
      15*(s.a-8*s.l/15)^2/56 + (s.l^2*s.w^2/4+s.H)/14 + s.terms.B := by
  obtain ⟨hq,hr,ha⟩ := balances hs.1
  change ((s.a-s.l)^2+s.l^2*s.w^2)/4 + s.H = s.terms.C+7*s.terms.energy at hr
  change s.a*(s.l-s.a)/2 = s.terms.energy+2*(s.H+s.terms.P+
    s.terms.B+s.terms.C) at ha
  change s.terms.Q = s.H+s.terms.P at hq
  linarith

theorem costs (h : Valid s) (hs : Balanced s) :
    s.p^2+s.q^2 < 7*s.l^2/15 ∧ s.T^2 < 49*s.l^2/195 := by
  have e := budget hs
  have hb := (domain h).2.2.2.2.1
  have z : s.terms.Q+13*s.terms.C/14 < 7*s.l^2/120 := by
    linarith [sq_nonneg (s.a-8*s.l/15),sq_nonneg (s.l*s.w),h.2.2.1]
  have v := (balances hs.1).1
  simp only [State.terms] at v z
  exact ⟨by linarith [sq_nonneg (s.l*s.x),sq_nonneg (s.l*s.y),sq_nonneg s.T,h.2.2.1],
    by linarith [sq_nonneg (s.l*s.y),sq_nonneg s.q]⟩

theorem second (h : Valid s) (hs : Balanced s) : 0 < s.v*s.q := by
  have hl := h.2.1
  have t : |s.T| < s.l := by
    rw [← sq_lt_sq₀ (abs_nonneg _) hl.le, sq_abs]
    linarith [(costs h hs).2,sq_pos_of_pos hl]
  have m := mul_le_mul_of_nonneg_left (sub_nonneg.mpr t.le)
    (show 0 ≤ s.l*|s.x*s.y| by positivity)
  have u : s.l*s.x*s.y*s.T ≤ s.l^2*(s.x^2+s.y^2)/2 := by
    have d := le_abs_self (s.l*s.x*s.y*s.T)
    rw [mul_assoc s.l,abs_mul,abs_mul,abs_of_pos hl] at d
    rw [abs_mul s.x] at m d
    have e : 2*(|s.x| * |s.y|) ≤ s.x^2+s.y^2 := by
      nlinarith [sq_nonneg (|s.x| - |s.y|),sq_abs s.x,sq_abs s.y]
    linarith [mul_le_mul_of_nonneg_left e (sq_nonneg s.l)]
  have v := (balances hs.1).1
  have y := hs.2.2.1
  have q : s.v*s.q = s.q^2+s.l^2*s.y^2-s.l*s.x*s.y*s.T := by
    simp only [State.q] at y ⊢
    linear_combination -s.l*s.y*y
  simp only [State.terms] at v
  linarith [sq_nonneg s.p,sq_nonneg s.q,h.2.2.1]

theorem wall (h : Valid s) (hm : Well s) (he : 0 ≤ s.E) : s.b = 0 := by
  have hs := balanced h (fixed hm)
  have p := (costs h hs).2
  have hl := h.2.1
  have g : 3/4 < s.a/s.l := (stable (domain h) hm.1 he).1
  have u := (lt_div_iff₀ hl).mp g
  have e : -3*s.l/4 ≤ s.T := by
    by_contra! bad
    linarith [sq_nonneg s.l,mul_pos (show 0 < -3*s.l/4 - s.T by linarith)
      (show 0 < 3*s.l/4 - s.T by linarith)]
  exact (mul_eq_zero.mp hs.2.2.2).resolve_right (show s.a+s.T ≠ 0 by linarith)

theorem mixed (h : Valid s) (hs : Balanced s) :
    -(7*s.l^2*s.w^2)/120 ≤ s.l*s.x*s.y*s.T := by
  have e := (costs h hs).1.le
  have z : s.l*s.x*s.y*s.T + (s.p^2+s.q^2)*s.w^2/8 =
      ((s.l*s.x-s.w*s.p/2)^2 + (s.l*s.y+s.w*s.q/2)^2)/2 := by
    linear_combination -s.l*s.x/2*hs.2.1 - s.l*s.y/2*hs.2.2.1
  linarith [mul_le_mul_of_nonneg_right e (sq_nonneg s.w),
    sq_nonneg (s.l*s.x-s.w*s.p/2),sq_nonneg (s.l*s.y+s.w*s.q/2)]

theorem split (hs : Balanced s) : s.drift = 2*s.H-s.pressure := by
  have x := hs.2.1
  have y := hs.2.2.1
  have q := (balances hs.1).1
  simp only [State.drift,State.terms,State.p,State.q] at x y q ⊢
  linear_combination s.l*s.x/2*x - s.l*s.y/2*y + 2*q

theorem defect (hs : Balanced s) :
    14*s.E-s.drift = ((s.a-s.l)^2+s.l^2*s.w^2+s.l*s.x*s.y*s.T)/2+s.terms.B := by
  rw [split hs]
  have e : s.k*s.G*s.T = s.T^2 + s.l*s.x*s.y*s.T + 2*s.terms.B := by
    have b := hs.2.2.2
    simp only [State.terms,State.T] at b ⊢
    linear_combination -16*s.k*s.b*b
  have r := (balances hs.1).2.1
  change ((s.a-s.l)^2+s.l^2*s.w^2)/4+s.H = s.T^2/4+7*s.E at r
  unfold State.pressure
  linarith

theorem bound (h : Valid s) (hs : Balanced s) :
    (s.a-s.l)^2/2 + 113*s.l^2*s.w^2/240 + s.terms.B ≤ 14*s.E-s.drift := by
  rw [defect hs]
  linarith [mixed h hs]

theorem strict (h : Valid s) (hs : Balanced s) :
    s.drift < 14*s.E := by
  have hi : s.a/s.l < 1 := (critical (domain h) hs.1).2
  have hp := sq_pos_of_ne_zero (sub_ne_zero.mpr ((div_lt_one h.2.1).mp hi).ne)
  linarith [bound h hs,sq_nonneg (s.l*s.w),(domain h).2.2.2.2.1]

theorem zero (h : Valid s) (hs : Balanced s) (hz : s.E = 0) :
    2*s.H < s.pressure ∧ s.drift < 0 := by
  have d := strict h hs
  rw [hz] at d
  exact ⟨by linarith [split hs],by linarith⟩

end FluxBalance
