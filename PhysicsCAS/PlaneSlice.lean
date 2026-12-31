module

public import PhysicsCAS.PlaneStress

/-! The shear equations still apply on the slice with fixed b. -/
@[expose] public section
noncomputable section
namespace PlaneContraction
open ScaleOrbit FluxBalance Dilation LeadingFields WindingTrial CeilingBudget
  ScaleCurvature OddLattice
set_option maxHeartbeats 1800000

variable {v : Point} {a c : ℝ}

theorem paired (h : Periods v) (hd : v.D=c*sumAt (grid a) v)
    (hm : Slice (grid a) c v) :
    IsLocalMin (fun x : ℝ × ℝ =>
      ({ofPoint v with x:=x.1,y:=x.2} : State).E) (v.dx,v.dy) := by
  let p := fun x : ℝ × ℝ => ({v with dx:=x.1,dy:=x.2} : Point)
  have hf := h.2.2.2.2.1
  have t := pull (a:=(v.dx,v.dy)) p hd hm (fun _ => rfl) rfl
    (by simp only [coords,p]; fun_prop) (fun _ => ⟨rfl,rfl,rfl⟩)
  filter_upwards [t] with x hx
  have eq : c*sumAt (grid a) (p x)=v.D := hd.symm
  rw [eq] at hx
  change v.inner/v.volume ≤ (p x).inner/v.volume at hx
  change (ofPoint v).E ≤ (ofPoint (p x)).E
  rw [FluxBalance.recover v hf,FluxBalance.recover (p x) hf]
  exact (div_le_div_iff_of_pos_right (LeadingFields.vol h)).mp hx

theorem sliceState (h : Periods v) (hd : v.D=c*sumAt (grid a) v)
    (hb : v.b=0) (hm : Slice (grid a) c v) :
    Valid (ofPoint v) ∧ OrbitMin (ofPoint v).terms ∧ Balanced (ofPoint v) ∧
    (ofPoint v).terms.B=0 := by
  have p := paired h hd hm
  have q := Dilation.pullback (orbital h hd hm)
  obtain ⟨hx,hy,hu,hv,hf,_,hz⟩ := h
  have hh := valid hx hy hu hv hf hz
  rw [←agree v hf] at q
  refine ⟨hh,q,balanced hh ⟨stationary q,?_,?_,?_⟩,?_⟩
  · exact (IsLocalMin.comp_continuous (g:=fun x : ℝ => (x,v.dy))
      (b:=v.dx) p (by fun_prop)).deriv_eq_zero
  · exact (IsLocalMin.comp_continuous (g:=fun y : ℝ => (v.dx,y))
      (b:=v.dy) p (by fun_prop)).deriv_eq_zero
  · rw [(slopeB (ofPoint v)).deriv]
    simp [ofPoint,hb]
  · simp [State.terms,ofPoint,hb]

end PlaneContraction
