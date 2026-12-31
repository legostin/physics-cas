module

public import PhysicsCAS.PlaneSlice

/-! Reduction of a physical ratio bound to a two-inequality problem.
The latter deliberately forgets some of the field equations. -/
@[expose] public section
noncomputable section
namespace Ratio
open ScaleOrbit FluxBalance LeadingFields WindingTrial CeilingBudget
  ScaleCurvature PlaneContraction OddLattice PlaneLimit
set_option maxHeartbeats 2600000

def secondCost (h p z e : ℝ) :=
  cubic h p z e+((2*p+h)^2-6*(z+28*e-h)*(2*p+h))*(4*z-h+p)

def Holds (n : ℝ) : Prop :=
  ∀ h p z e : ℝ, 0 ≤ h → 0 ≤ p → 0 ≤ z → 0 < e →
    cubic h p z e < 0 → secondCost h p z e < 0 → n*e < 48*e+h+2*p+2*z

theorem lower {n : ℝ} (hn : 48<n) (cert : PlaneLimit.Positive n) : Holds n := by
  intro h p z e hh hp hz he hf _
  by_contra! bad
  let r := n*e-(48*e+h+2*p+2*z)
  have hr : 0 ≤ r := sub_nonneg.mpr bad
  have hx : 0 < h+p+z+r := by
    unfold r
    linarith [mul_pos (sub_pos.mpr hn) he]
  have pc := cert h p z r hh hp hz hr hx
  have eq : (h+2*p+2*z+r)/(n-48) = e :=
    (div_eq_iff (sub_pos.mpr hn).ne').mpr (by unfold r; ring)
  rw [PlaneLimit.form,eq] at pc
  exact (not_lt.mpr hf.le) pc

theorem both {t : Terms} (hd : Dilation.Domain t) (hm : Dilation.OrbitMin t)
    (hb : t.B=0) (he : 0<t.energy)
    (f : cross t^2 ≤ I t*J t) (g : cross t^2 ≤ I t*J t-correction t) :
    cubic t.H t.P (t.C-21*t.energy) t.energy < 0 ∧
    secondCost t.H t.P (t.C-21*t.energy) t.energy < 0 := by
  obtain ⟨q,_,a,_⟩ := identities (Dilation.stationary hm) hb
  have c := PlaneContraction.strict hd hm hb he (f:=0) (by simpa using f)
  have d := PlaneContraction.strict hd hm hb he g
  simp only [available,A,a,correction,sumPQ,Z,K,ScaleCurvature.cost,q] at c d
  constructor
  · unfold PlaneLimit.cubic
    convert c using 1
    ring
  · unfold secondCost PlaneLimit.cubic
    convert d using 1
    ring

variable {n : ℝ} {v : Point} {a c : ℝ}

theorem reduced (cert : Holds n) (h : Periods v) (hc : 0 ≤ c)
    (hd : v.D=c*sumAt (grid a) v) (hb : v.b=0)
    (hm : Slice (grid a) c v) (he : 0<v.inner) : n*v.inner < v.D := by
  obtain ⟨val,ho,hs,b⟩ := sliceState h hd hb hm
  have hr := tangent h hc hd hb hm
  rw [← FluxBalance.recover v h.2.2.2.2.1] at he ⊢
  have hg := FluxBalance.domain val
  have sf := matrix he hr
  have sg := secondBound hg hs b he hr
  obtain ⟨u,w⟩ := both hg ho b he sf sg
  unfold State.E at he
  have f := cert _ _ _ _ hg.2.2.1.le hg.2.2.2.1 (sub_nonneg.mpr (radialCost ho)) he u w
  obtain ⟨q,d,_⟩ := identities hs.1 b
  change n*(ofPoint v).terms.energy < (ofPoint v).terms.D
  linarith

theorem fromSlice (cert : Holds n) (h : Periods v) (hc : 0 ≤ c) (hb : v.b=0)
    (hm : Slice (grid a) c v) (he : 0 < Ceiling.energy v a c) :
    n*Ceiling.energy v a c < Ceiling.casimir v a c := by
  let w : Point := {v with D:=c*sumAt (grid a) v}
  have hv : 0<w.volume := vol h
  have hd : w.D=c*sumAt (grid a) w := rfl
  have eq : Ceiling.energy v a c=w.inner/w.volume := value hd
  rw [eq] at he ⊢
  have hw : 0<w.inner := (div_pos_iff_of_pos_right hv).mp he
  have e : n*w.inner < w.D := reduced cert h hc hd hb hm hw
  rw [←mul_div_assoc]
  exact (div_lt_div_iff_of_pos_right hv).mpr e

theorem fromSign (cert : Holds n) (h : Periods v) (hc : 0 ≤ c)
    (hm : Minimum (grid a) c v) (he : 0 < Ceiling.energy v a c) :
    n*Ceiling.energy v a c < Ceiling.casimir v a c := by
  apply Ratio.fromSlice cert h hc _ (IsLocalMin.isLocalMinOn hm _) he
  let w : Point := {v with D:=c*sumAt (grid a) v}
  have hd : w.D=c*sumAt (grid a) w := rfl
  have eq : Ceiling.energy v a c=w.inner/w.volume := value hd
  rw [eq] at he
  have hw : 0<w.inner := (div_pos_iff_of_pos_right (vol (v:=w) h)).mp he
  have val : Valid (ofPoint w) :=
    valid h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.2
  rw [← FluxBalance.recover w h.2.2.2.2.1] at hw
  exact wall val (well (v:=w) h hd hm) hw.le

theorem monotone {m : ℝ} (h : Holds n) (hm : m ≤ n) : Holds m := by
  intro y p z e hy hp hz he h₁ h₂
  exact (mul_le_mul_of_nonneg_right hm he.le).trans_lt (h _ _ _ _ hy hp hz he h₁ h₂)

/-- The path used for the sharpness test cannot even be stationary
at fixed wall coordinate zero. The stationarity equations require Z ≥ 0. -/
theorem pathOutside {z : Terms} (hs : Dilation.Stationary z) (hb : z.B=0)
    {t r : ℝ} (ht : 0<t) (hr : 0<r)
    (h : z.H=4*(1+t)*r) (c : z.C-21*z.energy=(1+t)*r)
    (e : z.energy=(3/28)*r) : False := by
  have w := (identities hs hb).2.2.2
  linarith [sq_nonneg (z.a-z.l),sq_nonneg (z.l*z.w),mul_pos ht hr]

end Ratio
