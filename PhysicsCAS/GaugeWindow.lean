module

public import PhysicsCAS.GaugeCurve

/-! Combine a uniform rational envelope and a vanishing linear cap.
A large first flux contribution also consumes part of the latter. -/
@[expose] public section
noncomputable section
namespace GaugeCurve
open ScaleOrbit Dilation CeilingBudget ScaleCurvature FluxBalance PlaneContraction
set_option maxHeartbeats 3100000

def Bounds (r x y : ℝ) : Prop :=
  0 < r ∧ 104*r < 1 ∧ 0 < x ∧ x < cap r ∧ 0 ≤ y ∧ 2*x+3*y < 24*(1-104*r)

theorem combine (edge : Edge) (price : Price 12) {h p z e d x : ℝ} (hh : 0<h)
    (hp : 0≤p) (hz : 0≤z) (he : 0<e) (hd : d=total h p z e)
    (hZ : 0≤z+28*e-h) (hx : 0<x) (hb : x*bot h p z e ≤ top h p z e)
    (f : PlaneLimit.cubic h p z e < 0) (g : Ratio.secondCost h p z e < 0) :
    Bounds (e/d) x (p/d) := by
  subst d
  have a : 0<amp h p z e := by unfold amp; positivity
  have d : 0<total h p z e := by unfold total; positivity
  have den := allowance hh hp hz he hZ
  have b := basePos he (show 48*e≤total h p z e by unfold total; linarith)
  have t := edge h p z e hh hp hz he
  have u : x < cap (e/total h p z e) := by
    rw [normalize d,lt_div_iff₀ b]
    apply lt_of_mul_lt_mul_left _ (show 0≤bot h p z e by
      exact (by positivity : 0≤2*amp h p z e*total h p z e).trans den.le)
    calc
      _ = x * bot h p z e * base (total h p z e) e := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hb b.le
      _ < _ := t
  have v : 2*x*total h p z e < slope h p z := by
    apply lt_of_mul_lt_mul_left _ a.le
    rw [show amp h p z e * (2*x*total h p z e) =
      x*(2*amp h p z e*total h p z e) by ring]
    exact (mul_lt_mul_of_pos_left den hx).trans_le hb
  have w : 2*x*total h p z e+3*p < 24*(total h p z e-104*e) := by
    linarith [price h p z e hh.le hp hz he f g]
  have l : 104*e < total h p z e := by linarith [mul_pos hx d]
  refine ⟨div_pos he d,?_,hx,u,div_nonneg hp d.le,?_⟩
  · rwa [←mul_div_assoc,div_lt_one d]
  · field_simp
    linarith

theorem state (edge : Edge) (price : Price 12) {s : State} (hv : Valid s)
    (hm : OrbitMin s.terms) (hs : Balanced s) (hw : s.terms.B=0) (he : 0<s.E)
    (hr : ∀ k, 0≤response s k) :
    Bounds (s.E/s.terms.D) (deficit s.terms) (s.terms.P/s.terms.D) := by
  have hd := FluxBalance.domain hv
  obtain ⟨f,g⟩ := Ratio.both hd hm hw he (matrix he hr) (secondBound hd hs hw he hr)
  obtain ⟨hx,hb⟩ := estimate hd hm hw he
  obtain ⟨q,d,_,eq⟩ := identities hs.1 hw
  unfold State.E at he ⊢
  apply combine edge price hd.2.2.1 hd.2.2.2.1 (sub_nonneg.mpr (radialCost hm)) he _ _ hx hb f g
  · unfold total
    linarith
  · linarith [sq_nonneg (s.terms.a-s.terms.l),sq_nonneg (s.terms.l*s.terms.w)]

end GaugeCurve
