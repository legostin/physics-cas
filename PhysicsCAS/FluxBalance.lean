module

public import PhysicsCAS.Dilation

/-! The flux derivatives of the leading potential, in variables that
separate the seven periods from the two shears and the wall. -/
@[expose] public section
noncomputable section
namespace FluxBalance
open GaugeCeiling ScaleOrbit Dilation
set_option maxHeartbeats 2100000

structure State where
  a : ℝ
  l : ℝ
  w : ℝ
  H : ℝ
  k : ℝ
  u : ℝ
  v : ℝ
  G : ℝ
  x : ℝ
  y : ℝ
  b : ℝ
  D : ℝ

def ofPoint (p : Point) : State :=
  ⟨p.data.a,p.data.l,p.dw,p.data.H,charge/(p.X*p.Y*p.F*p.Z),
    charge*p.n/(p.X*p.V*p.W*p.Z),charge*p.m/(p.Y*p.U*p.W*p.Z),
    p.G,p.dx,p.dy,p.b,p.D⟩

def State.p (s : State) := s.u-s.l*s.w*s.x
def State.q (s : State) := s.v+s.l*s.w*s.y
def State.T (s : State) := s.k*(s.G+16*s.b^2)-s.l*s.x*s.y

def State.terms (s : State) : Terms :=
  ⟨s.a,s.l,s.w,s.H,(s.l^2*s.x^2+s.p^2)/4,(s.l^2*s.y^2+s.q^2)/4,
    8*s.k*s.a*s.b^2,s.T^2/4,s.D⟩

def State.E (s : State) := s.terms.energy

theorem agree (p : Point) (hf : 0<p.F) : (ofPoint p).terms = p.data := by
  simp only [ofPoint,State.terms,State.p,State.q,State.T,Point.data,bend,
    Terms.mk.injEq,true_and,and_true]
  simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow]
  constructor
  · field_simp
    ring
  · ring

theorem recover (p : Point) (hf : 0<p.F) : (ofPoint p).E = p.inner := by
  rw [State.E,agree p hf,ScaleOrbit.recover]

def Valid (s : State) := 0 < s.a ∧ 0 < s.l ∧ 0 < s.H ∧ 0 < s.k

theorem valid {p : Point} (hx : 0<p.X) (hy : 0<p.Y) (hu : 0<p.U) (hv : 0<p.V)
    (hf : 0<p.F) (hz : 0<p.Z) : Valid (ofPoint p) := by
  have := charge_pos
  simp only [Valid,ofPoint,Point.data,bend,magnetic]
  refine ⟨?_,?_,?_,?_⟩ <;> positivity

variable {s : State}

theorem domain (h : Valid s) : Domain s.terms := by
  obtain ⟨ha,hl,hh,hk⟩ := h
  simp only [Domain,State.terms]
  exact ⟨ha,hl,hh,by positivity,by positivity,by positivity⟩

def Balanced (s : State) :=
  Stationary s.terms ∧ s.l*s.x=s.w*s.p+s.T*s.y ∧
  s.l*s.y= -s.w*s.q+s.T*s.x ∧ s.b*(s.a+s.T)=0

def Fixed (s : State) :=
  Stationary s.terms ∧ deriv (fun x => ({s with x := x} : State).E) s.x = 0 ∧
    deriv (fun y => ({s with y := y} : State).E) s.y = 0 ∧
    deriv (fun b => ({s with b := b} : State).E) s.b = 0

def Well (s : State) :=
  OrbitMin s.terms ∧ IsLocalMin (fun x => ({s with x := x} : State).E) s.x ∧
    IsLocalMin (fun y => ({s with y := y} : State).E) s.y ∧
    IsLocalMin (fun b => ({s with b := b} : State).E) s.b

theorem fixed (hm : Well s) : Fixed s :=
  ⟨stationary hm.1,hm.2.1.deriv_eq_zero,hm.2.2.1.deriv_eq_zero,hm.2.2.2.deriv_eq_zero⟩

theorem slopeX (s : State) :
    HasDerivAt (fun x => ({s with x := x} : State).E)
      (s.l/2*(s.l*s.x-s.w*s.p-s.T*s.y)) s.x := by
  have d := hasDerivAt_id' s.x
  have e := (((((d.fun_pow 2).const_mul (s.l^2)).add
    (((d.const_mul (s.l*s.w)).const_sub s.u).fun_pow 2)).add
    (((d.const_mul (s.l*s.y)).const_sub (s.k*(s.G+16*s.b^2))).fun_pow 2)).div_const 4).add_const
    (s.E - s.terms.P - s.terms.C)
  convert e using 1
  · funext x
    simp only [State.E,State.terms,Terms.energy,Terms.orbit,State.p,State.q,State.T,Pi.add_apply]
    ring
  · simp only [State.p,State.T]
    ring

theorem slopeY (s : State) :
    HasDerivAt (fun y => ({s with y := y} : State).E)
      (s.l/2*(s.l*s.y+s.w*s.q-s.T*s.x)) s.y := by
  have d := hasDerivAt_id' s.y
  have e := (((((d.fun_pow 2).const_mul (s.l^2)).add
    (((d.const_mul (s.l*s.w)).const_add s.v).fun_pow 2)).add
    (((d.const_mul (s.l*s.x)).const_sub (s.k*(s.G+16*s.b^2))).fun_pow 2)).div_const 4).add_const
    (s.E - s.terms.Q - s.terms.C)
  convert e using 1
  · funext y
    simp only [State.E,State.terms,Terms.energy,Terms.orbit,State.p,State.q,State.T,Pi.add_apply]
    ring
  · simp only [State.q,State.T]
    ring

theorem slopeB (s : State) :
    HasDerivAt (fun b => ({s with b := b} : State).E)
      (16*s.k*(s.b*(s.a+s.T))) s.b := by
  have d := (hasDerivAt_id' s.b).fun_pow 2
  have e := ((d.const_mul (8*s.k*s.a)).add
    ((((((d.const_mul 16).const_add s.G).const_mul s.k).sub_const
      (s.l*s.x*s.y)).fun_pow 2).div_const 4)).add_const (s.E - s.terms.B - s.terms.C)
  convert e using 1
  · funext b
    simp only [State.E,State.terms,Terms.energy,Terms.orbit,State.p,State.q,State.T,Pi.add_apply]
    ring
  · simp only [State.T]
    ring

theorem balanced (h : Valid s) (hs : Fixed s) : Balanced s := by
  obtain ⟨_,hl,_,hk⟩ := h
  obtain ⟨h,x,y,b⟩ := hs
  rw [(slopeX s).deriv] at x
  rw [(slopeY s).deriv] at y
  rw [(slopeB s).deriv] at b
  have hl' : s.l/2 ≠ 0 := by positivity
  have hk' : 16*s.k ≠ 0 := by positivity
  exact ⟨h,by linarith [ (mul_eq_zero.mp x).resolve_left hl' ],
    by linarith [ (mul_eq_zero.mp y).resolve_left hl' ],(mul_eq_zero.mp b).resolve_left hk'⟩

end FluxBalance
