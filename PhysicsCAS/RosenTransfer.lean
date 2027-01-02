module

public import PhysicsCAS.RosenPeriod

/-! First integrals for neutral geodesics crossing a Rosen slab.
The transverse momenta, the norm and the momentum in the null
direction determine all velocities. Integrate in the optical clock. -/
@[expose] public section
noncomputable section
namespace Rosen
open Real MeasureTheory Function
set_option maxHeartbeats 2000000

/-- A is the square of the area radius. In (s,v,x,y) the metric is
A (-2 ds dv + exp(2w) dx² + exp(-2w) dy²). -/
def norm (A w l v x y : ℝ) :=
  A*(-2*l*v + exp (2*w)*x^2 + exp (-2*w)*y^2)

structure Launch where
  L : ℝ
  P : ℝ
  Q : ℝ
  mass : ℝ

@[ext] structure Readout where
  x : ℝ
  y : ℝ
  v : ℝ
  clock : ℝ

def step (p : Launch) (A w : ℝ) : Readout :=
  ⟨p.P*exp (-2*w)/p.L,p.Q*exp (2*w)/p.L,
   (p.P^2*exp (-2*w)+p.Q^2*exp (2*w)+p.mass^2*A)/(2*p.L^2),A/p.L⟩

def Conserves (p : Launch) (A w : ℝ) (z : Readout) : Prop :=
  p.L*z.clock=A ∧ p.L*exp (2*w)*z.x=p.P ∧ p.L*exp (-2*w)*z.y=p.Q ∧
    norm A w 1 z.v z.x z.y = -p.mass^2*z.clock^2

theorem firstIntegrals (p : Launch) (A w : ℝ) (h : p.L≠0) :
    Conserves p A w (step p A w) := by
  simp only [Conserves,norm,step,show -2*w= -(2*w) by ring,exp_neg]
  refine ⟨?_,?_,?_,?_⟩ <;> field_simp
  ring

theorem velocity {p : Launch} {A w : ℝ} {z : Readout} (h : p.L≠0) (ha : 0<A)
    (hc : Conserves p A w z) : z=step p A w := by
  obtain ⟨a,b,c,d⟩ := firstIntegrals p A w h
  obtain ⟨t,x,y,v⟩ := hc
  have et := mul_left_cancel₀ h (t.trans a.symm)
  have ex := mul_left_cancel₀ (mul_ne_zero h (exp_pos _).ne') (x.trans b.symm)
  have ey := mul_left_cancel₀ (mul_ne_zero h (exp_pos _).ne') (y.trans c.symm)
  rw [et,ex,ey] at v
  have e := v.trans d.symm
  unfold norm at e
  have ev : z.v=(step p A w).v := by
    linarith only [mul_left_cancel₀ ha.ne' e]
  exact Readout.ext ex ey ev et

def integral (f : ℝ → ℝ) (t : ℝ) := ∫ s in (0:ℝ)..t, f s
def kernel (w : ℝ → ℝ) (k t : ℝ) := integral (fun s => exp (k*w s)) t

def data (A w : ℝ → ℝ) (p : Launch) (t : ℝ) : Readout :=
  ⟨p.P*kernel w (-2) t/p.L,p.Q*kernel w 2 t/p.L,
    (p.P^2*kernel w (-2) t+p.Q^2*kernel w 2 t+p.mass^2*integral A t)/(2*p.L^2),
    integral A t/p.L⟩

def Tracks (z : ℝ → Readout) (d : Readout) (s : ℝ) : Prop :=
  HasDerivAt (fun t => (z t).x) d.x s ∧ HasDerivAt (fun t => (z t).y) d.y s ∧
    HasDerivAt (fun t => (z t).v) d.v s ∧ HasDerivAt (fun t => (z t).clock) d.clock s

theorem primitive {f : ℝ → ℝ} (h : Continuous f) (s : ℝ) :
    HasDerivAt (integral f) (f s) s :=
  intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem tracks {A w : ℝ → ℝ} (ha : Continuous A) (hw : Continuous w) (p : Launch) (s : ℝ) :
    Tracks (data A w p) (step p (A s) (w s)) s := by
  have i (k : ℝ) : HasDerivAt (kernel w k) (exp (k*w s)) s :=
    primitive (f:=fun x => exp (k*w x)) (by fun_prop) s
  have a := primitive ha s
  exact ⟨((i (-2)).const_mul p.P).div_const p.L,((i 2).const_mul p.Q).div_const p.L,
    ((((i (-2)).const_mul (p.P^2)).add ((i 2).const_mul (p.Q^2))).add
      (a.const_mul (p.mass^2))).div_const (2*p.L^2),a.div_const p.L⟩

theorem initial (A w : ℝ → ℝ) (p : Launch) : data A w p 0 = ⟨0,0,0,0⟩ := by
  simp [data,kernel,integral]

theorem transfer {w : ℝ → ℝ} {T : ℝ} (hc : Continuous w) (hp : Periodic w T)
    {n : ℕ} (hn : 0<n) (A : ℝ → ℝ) (p : Launch) :
    data A (repeatAt w n) p T=data A w p T := by
  have k (r : ℝ) : kernel (repeatAt w n) r T=kernel w r T :=
    response hc hp hn (F:=fun t => exp (r*t)) (by fun_prop)
  simp only [data,k]

theorem increments {f g d : ℝ → ℝ} {T : ℝ}
    (a : ∀ s ∈ Set.uIcc 0 T, HasDerivAt f (d s) s)
    (b : ∀ s ∈ Set.uIcc 0 T, HasDerivAt g (d s) s) :
    f T-f 0 = g T-g 0 := by
  have u (s) (hs : s ∈ Set.uIcc 0 T) : HasDerivAt (fun x => f x-g x) 0 s := by
    have r := (a s hs).sub (b s hs)
    rw [sub_self] at r
    exact r
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f':=fun _ : ℝ => (0:ℝ)) u (continuous_const.intervalIntegrable _ _)
  simp only [intervalIntegral.integral_zero] at h
  linarith

theorem readout {A w : ℝ → ℝ} (ha : Continuous A) (hw : Continuous w)
    {p : Launch} (hp : p.L ≠ 0) {T : ℝ} {z r : ℝ → Readout}
    (h : ∀ s ∈ Set.uIcc 0 T, 0<A s ∧ Tracks z (r s) s ∧ Conserves p (A s) (w s) (r s)) :
    z T = ⟨(z 0).x + (data A w p T).x,(z 0).y + (data A w p T).y,
      (z 0).v + (data A w p T).v,(z 0).clock + (data A w p T).clock⟩ := by
  have b (s) (hs : s ∈ Set.uIcc 0 T) : Tracks z (step p (A s) (w s)) s := by
    obtain ⟨u,v,e⟩ := h s hs
    rwa [←velocity hp u e]
  have a := tracks ha hw p
  have x := increments (fun s hs => (b s hs).1) (fun s _ => (a s).1)
  have y := increments (fun s hs => (b s hs).2.1) (fun s _ => (a s).2.1)
  have v := increments (fun s hs => (b s hs).2.2.1) (fun s _ => (a s).2.2.1)
  have c := increments (fun s hs => (b s hs).2.2.2) (fun s _ => (a s).2.2.2)
  rw [initial] at x y v c
  apply Readout.ext <;> dsimp <;> linarith

end Rosen
