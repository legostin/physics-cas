module

public import PhysicsCAS.PlaneBudget

/-! A lower bound on D/E from the full plane contraction matrix. -/
@[expose] public section
noncomputable section
namespace PlaneLimit
open ScaleOrbit FluxBalance LeadingFields WindingTrial CeilingBudget ScaleCurvature
  PlaneContraction Dilation OddLattice
set_option maxHeartbeats 2600000

def cubic (h p z e : ℝ) :=
  let c := 21*e+z
  let q := h+p
  let a := q+c+e/2
  let b := c+7*e-h
  let u := a^2+(2*a+c+e/2+p+q)*(b+p+q+e/2)-(2*q+c+2*e)*b
  b*(p+q+4*c-6*e)^2-u*(4*z-2*h+q)

def form (n h p z r : ℝ) := cubic h p z ((h+2*p+2*z+r)/(n-48))
def Positive (n : ℝ) : Prop := ∀ h p z r : ℝ, 0 ≤ h → 0 ≤ p → 0 ≤ z → 0 ≤ r →
  0 < h+p+z+r → 0 < form n h p z r

theorem condition {t : Terms} (hd : Domain t) (hm : OrbitMin t)
    (hb : t.B=0) (he : 0<t.energy) (hp : cross t^2 ≤ I t*J t) :
    cubic t.H t.P (t.C-21*t.energy) t.energy ≤ 0 := by
  obtain ⟨q,_,a,_⟩ := identities (stationary hm) hb
  have c := PlaneContraction.restriction hd hm hb he hp
  simp only [available,A,a,Z,K,ScaleCurvature.cost,q] at c
  unfold cubic
  convert c using 1
  ring

theorem result {n : ℝ} (hn : 48<n) (p : Positive n) {t : Terms}
    (hd : Domain t) (hm : OrbitMin t) (hb : t.B=0) (he : 0<t.energy)
    (hp : cross t^2 ≤ I t*J t) : n*t.energy < t.D := by
  have c := condition hd hm hb he hp
  obtain ⟨q,d,_⟩ := identities (stationary hm) hb
  by_contra! bad
  have hz := sub_nonneg.mpr (radialCost hm)
  have hr := sub_nonneg.mpr bad
  have hh := hd.2.2.1
  have ht := hd.2.2.2.1
  have f := p _ _ _ _ hh.le ht hz hr (by linarith)
  have e : (t.H+2*t.P+2*(t.C-21*t.energy)+(n*t.energy-t.D))/(n-48) = t.energy :=
    (div_eq_iff (sub_pos.mpr hn).ne').mpr (by linarith)
  rw [form,e] at f
  exact (not_lt.mpr c) f

variable {n : ℝ} {v : Point} {a c : ℝ}

theorem restricted (hn : 48<n) (cert : Positive n) (h : Periods v) (hc : 0 ≤ c)
    (hd : v.D=c*sumAt (grid a) v) (hb : v.b=0)
    (hm : Slice (grid a) c v) (he : 0<v.inner) : n*v.inner < v.D := by
  have h₁ := tangent h hc hd hb hm
  have h₂ := Dilation.pullback (orbital h hd hm)
  obtain ⟨hx,hy,hu,hv,hf,_,hz⟩ := h
  rw [← FluxBalance.recover v hf] at he ⊢
  rw [← agree v hf] at h₂
  exact result hn cert (FluxBalance.domain (valid hx hy hu hv hf hz)) h₂
    (by simp [State.terms,ofPoint,hb]) he (matrix he h₁)

theorem fromSlice (hn : 48<n) (cert : Positive n)
    (h : Periods v) (hc : 0 ≤ c) (hb : v.b=0)
    (hm : Slice (grid a) c v) (he : 0 < Ceiling.energy v a c) :
    n*Ceiling.energy v a c < Ceiling.casimir v a c := by
  let w : Point := {v with D:=c*sumAt (grid a) v}
  have hv : 0<w.volume := vol h
  have hd : w.D=c*sumAt (grid a) w := rfl
  have eq : Ceiling.energy v a c=w.inner/w.volume := value hd
  rw [eq] at he ⊢
  have hw : 0<w.inner := (div_pos_iff_of_pos_right hv).mp he
  have e : n*w.inner < w.D := restricted hn cert h hc hd hb hm hw
  rw [←mul_div_assoc]
  exact (div_lt_div_iff_of_pos_right hv).mpr e

theorem fromSign (hn : 48<n) (cert : Positive n)
    (h : Periods v) (hc : 0 ≤ c) (hm : Minimum (grid a) c v)
    (he : 0 < Ceiling.energy v a c) :
    n*Ceiling.energy v a c < Ceiling.casimir v a c := by
  apply fromSlice hn cert h hc _ (IsLocalMin.isLocalMinOn hm _) he
  let w : Point := {v with D:=c*sumAt (grid a) v}
  have hv : 0<w.volume := vol h
  have hd : w.D=c*sumAt (grid a) w := rfl
  have eq : Ceiling.energy v a c=w.inner/w.volume := value hd
  rw [eq] at he
  have hw : 0<w.inner := (div_pos_iff_of_pos_right hv).mp he
  obtain ⟨hx,hy,hu,hyv,hf,hw₁,hz⟩ := h
  rw [←FluxBalance.recover w hf] at hw
  exact wall (valid (p:=w) hx hy hu hyv hf hz) (well (v:=w) ⟨hx,hy,hu,hyv,hf,hw₁,hz⟩ hd hm) hw.le

end PlaneLimit
