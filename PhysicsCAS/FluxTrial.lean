module

public import PhysicsCAS.FluxSharp

/-! An exact finite trial obtained by keeping dx fixed. It gives an
off-shell statement without continuation. x, y in State denote shears. -/
@[expose] public section
noncomputable section
namespace FluxTrial
open FluxBalance GaugeCeiling ScaleOrbit Real
set_option maxHeartbeats 3900000

def move (v : Point) (t : ℝ) : Point :=
  ⟨v.X/t^8,v.Y/t^2,v.U/t^2,v.V/t^2,v.F/t^2,v.W/t^2,v.Z/t^2,
    v.dx,v.dy*t^3,v.dw,v.b*√(1/t^3),v.n/t^3,v.m*t^3,v.G/t^3,v.D*t^22⟩

def lift (s : State) (t : ℝ) : State :=
  ⟨s.a*t^8,s.l*t^8,s.w,s.H*t^22,s.k*t^14,s.u*t^11,s.v*t^11,
    s.G/t^3,s.x,s.y*t^3,s.b*√(1/t^3),s.D*t^22⟩

theorem commute (v : Point) {t : ℝ} (ht : 0<t) :
    ofPoint (move v t) = lift (ofPoint v) t := by
  simp only [move,lift,ofPoint,Point.data,State.mk.injEq,bend,magnetic,true_and,and_true]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,← inv_pow]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> field_simp

theorem volume (v : Point) (t : ℝ) :
    (move v t).volume = v.volume/t^20 := by
  simp only [Point.volume,move,div_eq_mul_inv,← inv_pow]
  ring

theorem gauge (v : Point) (t : ℝ) :
    let u := move v t
    gaugeSq u.X u.Y u.U u.V u.F u.W =
    t^18*gaugeSq v.X v.Y v.U v.V v.F v.W := by
  simp only [move,gaugeSq,div_eq_mul_inv,mul_inv_rev,inv_inv,← inv_pow]
  ring

theorem scale (v : Point) (t : ℝ) :
    let u := move v t
    planckSq u.X u.Y u.U u.V u.F u.W u.Z =
    planckSq v.X v.Y v.U v.V v.F v.W v.Z / t^20 := by
  simp only [move,planckSq,div_eq_mul_inv,← inv_pow]
  ring

def A (s : State) :=
  ((s.a-s.l)^2+s.l^2*s.w^2+s.l^2*s.x^2*(1+s.w^2))/4
def J (s : State) := s.u*s.l*s.w*s.x/2

def trial (s : State) (z : ℝ) :=
  s.E + (z-1)*((1+z)*A s - J s + s.terms.B)

theorem exactTrial (s : State) {t : ℝ} (ht : 0<t) :
    (lift s t).E=t^22*trial s (1/t^3) := by
  have e : (lift s t).T = s.T*t^11 := by
    simp only [State.T,lift,mul_pow,sq_sqrt (show 0 ≤ 1/t^3 by positivity)]
    field_simp
  have b : (lift s t).terms.B = t^19*s.terms.B := by
    simp only [State.terms,lift,mul_pow,sq_sqrt (show 0 ≤ 1/t^3 by positivity)]
    field_simp
  have c : (lift s t).terms.C = t^22*s.terms.C := by
    change (lift s t).T^2/4 = t^22*(s.T^2/4)
    rw [e]
    ring
  have q : (lift s t).terms.Q = t^22*s.terms.Q := by
    simp only [State.terms,lift,State.q]
    ring
  have eq : ∀ u : State, u.E = ((u.a-u.l)^2+u.l^2*u.w^2+u.l^2*u.x^2+u.p^2)/4+
      u.H+u.terms.Q+u.terms.B-u.D+u.terms.C := by
    intro u
    simp only [State.E,Terms.energy,Terms.orbit,State.terms]
    ring
  rw [eq,b,c,q,trial,eq]
  simp only [A,J,State.p,lift]
  field_simp
  ring

theorem factor (v : Point) {t : ℝ} (hf : 0<v.F) (ht : 0<t) :
    t^20*(move v t).inner=t^42*trial (ofPoint v) (1/t^3) := by
  have h : 0<(move v t).F := div_pos hf (pow_pos ht _)
  rw [←FluxBalance.recover _ h,commute v ht,exactTrial _ ht]
  ring

end FluxTrial
