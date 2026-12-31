module

public import PhysicsCAS.GaugeLine

/-! Energy, the wall coupling and the Planck scale in the leading potential.
Lengths are in eleven-dimensional Planck units. Both potential terms omit
the same overall positive constant. The redundant D field is ignored. -/
@[expose] public section
noncomputable section
namespace Tradeoff
open ScaleOrbit LeadingFields GaugeCurve GaugeCeiling FluxBalance WindingTrial
  PlaneContraction OddLattice Real
set_option maxHeartbeats 2600000

def gauge (v : Point) := gaugeSq v.X v.Y v.U v.V v.F v.W
def mass (v : Point) := planckSq v.X v.Y v.U v.V v.F v.W v.Z
def geometry (v : Point) := product5 v.U v.V v.F v.W v.Z
def coupling (v : Point) := gauge v * geometry v / (2*π)^10
def fraction (v : Point) (a c : ℝ) := Ceiling.energy v a c / Ceiling.casimir v a c
def share (v : Point) (a c : ℝ) := (v.data.P/v.volume) / Ceiling.casimir v a c

def Result (v : Point) (a c : ℝ) : Prop :=
  let r := fraction v a c
  let s := coupling v
  let y := share v a c
  0 < r ∧ 104*r < 1 ∧ 0 ≤ y ∧ 12+143*r<s ∧ s<16 ∧
  (1≤190*r → 64/5<s) ∧ 16<s*(1+cap r) ∧ 16<s*(13-1248*r-3*y/2) ∧
  s * mass v = v.Z*geometry v/(2*π)^11 ∧
  (12+143*r)*mass v < v.Z*geometry v/(2*π)^11

variable {v : Point} {a c : ℝ}

theorem simplifyProduct (h : Periods v) : coupling v = 16*(v.data.a/v.data.l) := by
  obtain ⟨hx,hy,hu,hv,hf,hw,hz⟩ := h
  have := Real.pi_pos
  rw [coupling,gauge,geometry,cancellation hx hy hu hv hf hw hz]
  change 16*(2*π)^10*(v.data.a/v.data.l)/(2*π)^10=_
  field_simp

theorem productMass (h : Periods v) :
    coupling v * mass v = v.Z*geometry v/(2*π)^11 := by
  have eq := compactify h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 v.Z
  change gauge v * mass v = _ at eq
  calc
    _ = (gauge v*mass v) * geometry v/(2*π)^10 := by unfold coupling; ring
    _ = _ := by rw [eq,pow_succ (2*π) 10]; ring

theorem asDeficit (h : Periods v) : 0 < coupling v ∧
    16 / coupling v - 1 = deficit (ofPoint v).terms := by
  have val := valid (p:=v) h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.2
  have ha : 0<v.data.a := val.1
  have hl : 0<v.data.l := val.2.1
  rw [simplifyProduct h,agree v h.2.2.2.2.1,deficit]
  refine ⟨by positivity,?_⟩
  field_simp

theorem assemble (h : Periods v)
    (b : Bounds (fraction v a c) (16/coupling v-1) (share v a c)) : Result v a c := by
  obtain ⟨l,u,d,q,t⟩ := productBounds (asDeficit h).1 b
  have eq := productMass h
  refine ⟨b.1,b.2.1,b.2.2.2.2.1,l,u,d,q,t,eq,?_⟩
  rw [←eq]
  apply mul_lt_mul_of_pos_right l
  obtain ⟨hx,hy,hu,hv,hf,hw,hz⟩ := h
  have := Real.pi_pos
  unfold mass planckSq
  positivity

theorem fromSlice (edge : Edge) (price : Price 12) (h : Periods v)
    (hc : 0 ≤ c) (hw : v.b=0) (hm : Slice (grid a) c v)
    (he : 0 < Ceiling.energy v a c) : Result v a c := by
  let w : Point := {v with D:=c*sumAt (grid a) v}
  have hv : 0<w.volume := vol h
  have hd : w.D=c*sumAt (grid a) w := rfl
  have eq : Ceiling.energy v a c=w.inner/w.volume := value hd
  rw [eq] at he
  have ht : 0<w.inner := (div_pos_iff_of_pos_right hv).mp he
  obtain ⟨val,ho,hs,b⟩ := sliceState (v:=w) h hd hw hm
  rw [←FluxBalance.recover w h.2.2.2.2.1] at ht
  have t := GaugeCurve.state edge price val ho hs b ht (tangent (v:=w) h hc hd hw hm)
  apply assemble h
  rw [asDeficit h |>.2,fraction,share,eq]
  change Bounds ((w.inner/w.volume)/(w.D/w.volume))
    (deficit (ofPoint w).terms) ((w.data.P/w.volume)/(w.D/w.volume))
  rw [div_div_div_cancel_right₀ hv.ne',div_div_div_cancel_right₀ hv.ne',
      ←FluxBalance.recover w h.2.2.2.2.1,←agree w h.2.2.2.2.1]
  exact t

theorem fromSign (edge : Edge) (price : Price 12) (h : Periods v)
    (hc : 0 ≤ c) (hm : Minimum (grid a) c v)
    (he : 0 < Ceiling.energy v a c) : Result v a c := by
  apply fromSlice edge price h hc _ (IsLocalMin.isLocalMinOn hm _) he
  let w : Point := {v with D:=c*sumAt (grid a) v}
  have hd : w.D=c*sumAt (grid a) w := rfl
  have eq : Ceiling.energy v a c=w.inner/w.volume := value hd
  rw [eq] at he
  have hw : 0<w.inner := (div_pos_iff_of_pos_right (vol (v:=w) h)).mp he
  rw [←FluxBalance.recover w h.2.2.2.2.1] at hw
  have val : Valid (ofPoint w) :=
    valid h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.2
  exact wall val (well (v:=w) h hd hm) hw.le

end Tradeoff
