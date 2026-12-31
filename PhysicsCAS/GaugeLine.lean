module

public import PhysicsCAS.GaugeWindow

/-! Direct consequences for the product of the coupling squared with
the five short periods, divided by (2π)^10. -/
@[expose] public section
noncomputable section
namespace GaugeCurve
set_option maxHeartbeats 1600000

variable {r s y : ℝ}

theorem tangentLine (hr : 0<r) (hu : 104*r<1) :
    (12+143*r)*(1+cap r)<16 := by
  have hn : 0 < 173-660*r := by linarith
  have hd := basePos hr (show 48*r≤1 by linarith)
  rw [cap,add_div_eq_mul_add_div _ _ hd.ne',←mul_div_assoc,div_lt_iff₀ hd]
  unfold head base
  linarith [mul_pos (sq_pos_of_pos hr) hn]

theorem at190 (hr : 0<r) (hu : 104*r<1) (h : 1≤190*r) : cap r < 1/4 := by
  have hd := basePos hr (show 48*r≤1 by linarith)
  have a : 0≤r-1/190 := by linarith
  have b : 0<196-1020*(r+1/190) := by linarith
  rw [cap,div_lt_iff₀ hd]
  unfold head base
  linarith [mul_nonneg a b.le]

theorem productBounds (hs : 0<s) (h : Bounds r (16/s-1) y) :
    12+143*r<s ∧ s<16 ∧ (1≤190*r → 64/5<s) ∧
    16<s*(1+cap r) ∧ 16<s*(13-1248*r-3*y/2) := by
  obtain ⟨hr,hu,hx,hc,_,hp⟩ := h
  have a : 16<s*(1+cap r) := by
    rw [mul_comm,←div_lt_iff₀ hs]
    linarith
  have b : 16<s*(13-1248*r-3*y/2) := by
    rw [mul_comm,←div_lt_iff₀ hs]
    linarith
  have t := tangentLine hr hu
  have v := (lt_div_iff₀ hs).mp (show 1<16/s by linarith)
  refine ⟨?_,by linarith,?_,a,b⟩
  · exact lt_of_mul_lt_mul_right (t.trans a) (by linarith : 0≤1+cap r)
  · intro big
    linarith [(div_lt_iff₀ hs).mp (show 16/s<5/4 by linarith [at190 hr hu big])]

end GaugeCurve
