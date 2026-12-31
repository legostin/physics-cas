module

public import PhysicsCAS.CeilingBudget
public import PhysicsCAS.WindingGeometry

/-! A sufficient sign certificate for V / 𝒟 < 1/n. A negative
value of the form only rejects this certificate, not the bound. -/
@[expose] public section
noncomputable section
namespace EnergyLimit
open ScaleOrbit FluxBalance ScaleCurvature WindingTrial CeilingBudget
set_option maxHeartbeats 1300000

def form (n h p z r : ℝ) :=
  let e := (h+2*p+2*z+r)/(n-48)
  let c := 21*e+z
  let a := h+p+c+e/2
  let f := 3*p+3*h/2+2*c+9*e/2
  (c+7*e-h)*(2*p+h+4*c-6*e)^2-(a^2+f^2)*(4*z-h+p)

def Positive (n : ℝ) : Prop := ∀ h p z r : ℝ, 0 ≤ h → 0 ≤ p → 0 ≤ z → 0 ≤ r →
  0 < h+p+z+r → 0 < form n h p z r

theorem reduce {n : ℝ} (hn : 48 < n) {t : Terms}
    (hs : Dilation.Stationary t) (hb : t.B=0) :
    form n t.H t.P (t.C-21*t.energy) (n*t.energy-t.D) =
      Z t*K t^2-(A t^2+allowance t^2)*cost t := by
  obtain ⟨q,d,a,_⟩ := identities hs hb
  have he : (t.H+2*t.P+2*(t.C-21*t.energy)+(n*t.energy-t.D))/(n-48) = t.energy :=
    (div_eq_iff (sub_pos.mpr hn).ne').mpr (by linarith)
  simp only [form,he]
  simp only [A,a,allowance,Z,K,cost,d,q]
  ring

theorem reduced {n : ℝ} (hn : 48<n) (cert : Positive n) {s : State}
    (h : Valid s) (hm : Dilation.OrbitMin s.terms) (hb : s.terms.B=0)
    (he : 0<s.E) (hw : |shear s| ≤ s.D-3*s.E/2) :
    n*s.E < s.D := by
  have hg := FluxBalance.domain h
  have hc := cubic hg hm hb he (bound hw)
  rw [←reduce hn (Dilation.stationary hm) hb] at hc
  by_contra! bad
  have hz := sub_nonneg.mpr (radialCost hm)
  have hr : 0 ≤ n*s.terms.energy-s.terms.D := sub_nonneg.mpr bad
  have hh := hg.2.2.1
  have hp := hg.2.2.2.1
  exact (not_lt.mpr hc) (cert _ _ _ _ hh.le hp hz hr (by linarith))

theorem sufficient {n : ℝ} (hn : 48<n) (cert : Positive n) {s : State}
    (h : Valid s) (hm : Well s) (he : 0<s.E) (hw : |shear s| ≤ s.D-3*s.E/2) :
    n*s.E < s.D := by
  have hb : s.terms.B = 0 := by
    simp [State.terms,wall h hm he.le]
  exact reduced hn cert h hm.1 hb he hw

variable {ι : Type*} {v : Point} {c : ℝ}

theorem boundAt {n : ℝ} (hn : 48<n) (cert : Positive n)
    (f : ι → Mode) (hc : 0 ≤ c) (hz : 0<v.Z) (hf : 0<v.F)
    (hnz : ∀ i, (f i).z ≠ 0)
    (hs : Summable (fun i => weight (block v (f i)).r)) (hd : v.D=c*sumAt f v)
    (h : Valid (ofPoint v)) (hm : Well (ofPoint v)) (hw : localTest f v c)
    (he : 0<v.inner) : n*v.inner < v.D := by
  rw [← FluxBalance.recover v hf] at he ⊢
  exact sufficient hn cert h hm he
    (both _ (regular f v hz hnz hs) hc hd (toState f v hf hw))

end EnergyLimit
