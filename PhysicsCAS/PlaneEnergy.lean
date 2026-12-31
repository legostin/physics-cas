module

public import PhysicsCAS.PlaneContraction

/-! Clear only the positive volume and squared length factors. The resulting
majorant has no derivatives of the Casimir sum. -/
@[expose] public section
noncomputable section
namespace PlaneContraction
open ScaleOrbit FluxBalance LeadingFields WindingTrial GaugeCeiling
set_option maxHeartbeats 2900000

def lift (s : State) (f g h d : ℝ) : State :=
  ⟨s.a*f,s.l/f,(f*s.w+h)/g,s.H,s.k/f,s.u/g,s.v/g,s.G,s.x,s.y,s.b,d⟩

def X (s : State) := s.l^2*(s.x^2+s.y^2)/4
def Y (s : State) := (s.p^2+s.q^2)/4
def M (s : State) := s.l^2*s.w^2/4+Y s
def detune (s : State) (f : ℝ) := (s.a*f^2-s.l)^2/4+X s+s.terms.C
def envelope (s : State) (f g h : ℝ) :=
  detune s f*g^2+(s.H-s.D)*(f*g)^2+
  (f^2*M s+2*shear s*(f*h)+bendCost s*h^2)-s.E*(f*g)^3

theorem commute (v : Point) (f g h d : ℝ) :
    ofPoint (point v f g h d) = lift (ofPoint v) f g h d := by
  simp only [point,lift,ofPoint,Point.data,State.mk.injEq,bend,magnetic,true_and,and_true]
  simp only [div_eq_mul_inv,mul_inv_rev]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring

variable {s : State}

theorem energy (s : State) (hb : s.b=0) :
    s.E=detune s 1+s.H-s.D+M s := by
  simp only [State.E,detune,M,X,Y,State.terms,Terms.energy,Terms.orbit,hb]
  ring

theorem shiftEnergy (s : State) (hb : s.b=0) (f g h d : ℝ) (hf : 0<f) (hg : 0<g) :
    (f*g)^2*((lift s f g h d).E+d) =
    detune s f*g^2+s.H*(f*g)^2+f^2*M s+2*shear s*(f*h)+bendCost s*h^2 := by
  rw [energy _ (show (lift s f g h d).b=0 from hb)]
  simp only [lift,detune,M,X,Y,shear,bendCost,State.terms,State.p,State.q,State.T,hb]
  field_simp
  ring

theorem majorant (hb : s.b=0) (f g h d : ℝ) (hf : 0<f) (hg : 0<g)
    (hd : s.D ≤ d) (hm : s.E ≤ (lift s f g h d).E/(f*g)) : 0 ≤ envelope s f g h := by
  have q := (le_div_iff₀ (mul_pos hf hg)).mp hm
  have a := shiftEnergy s hb f g h d hf hg
  unfold envelope
  linear_combination (f*g)^2*q + (f*g)^2*hd + a

end PlaneContraction
