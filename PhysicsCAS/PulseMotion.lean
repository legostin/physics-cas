module

public import PhysicsCAS.PulseField

/-! All neutral crossings can be parametrized by the affine coordinate u.
For squared norm −m, the v increment is half mΔu plus a transverse
boundary term. This remains regular as the transverse position map
loses rank. -/
@[expose] public section
noncomputable section
namespace Brinkmann
open Rosen (Axis sum4)
open Rosen.Axis
open Set Pulse
set_option maxHeartbeats 1800000

def tangent (x y : State) (w : ℝ) : Axis → ℝ
  | S => 1
  | V => w
  | X => x.2
  | Y => y.2

def sq (p q : ℝ → ℝ) (s : ℝ) (x y : State) (w : ℝ) :=
  let u := tangent x y w
  sum4 fun j => sum4 fun k => tensor p q s x.1 y.1 j k*u j*u k

def accel (p q : ℝ → ℝ) (s : ℝ) (x y : State) (w : ℝ) (i : Axis) :=
  let u := tangent x y w
  Neg.neg (sum4 fun j => sum4 fun k => gamma p q s x.1 y.1 i j k*u j*u k)

structure Geodesic (p q : ℝ → ℝ) (m : ℝ) (x y : ℝ → State) (v w : ℝ → ℝ) : Prop where
  xdot : ∀ s ∈ Icc 0 4, HasDerivAt (fun t => (x t).1) (x s).2 s
  ydot : ∀ s ∈ Icc 0 4, HasDerivAt (fun t => (y t).1) (y s).2 s
  vdot : ∀ s ∈ Icc 0 4, HasDerivAt v (w s) s
  equation : ∀ s ∈ Icc 0 4, ∀ i, HasDerivAt
    (fun t => tangent (x t) (y t) (w t) i) (accel p q s (x s) (y s) (w s) i) s
  norm : ∀ s ∈ Icc 0 4, sq p q s (x s) (y s) (w s)= -m

def action (x : State) := x.1*x.2
def rate (p : ℝ → ℝ) (t : ℝ) (x : State) := x.2^2-p t*x.1^2

def speed (p q : ℝ → ℝ) (m : ℝ) (x y : ℝ → State) (t : ℝ) :=
  (m+rate p t (x t)+rate q t (y t))/2

def path (m z : ℝ) (x y : ℝ → State) (t : ℝ) :=
  z+(m*t+action (x t)+action (y t)-action (x 0)-action (y 0))/2

variable {p q : ℝ → ℝ} {x y : ℝ → State} {m z : ℝ} {v w : ℝ → ℝ}

theorem normFormula (s : ℝ) (a b : State) (c : ℝ) :
    sq p q s a b c=rate p s a+rate q s b-2*c := by
  simp [sq,sum4,tensor,metric,U,tangent,rate]
  ring

theorem Geodesic.rays (g : Geodesic p q m x y v w) :
    Ray p 4 x ∧ Ray q 4 y ∧ ∀ s ∈ Icc 0 4, w s=speed p q m x y s := by
  refine ⟨⟨g.xdot,?_⟩,⟨g.ydot,?_⟩,?_⟩
  · intro s h
    simpa [tangent,accel,sum4,gamma,connection] using g.equation s h X
  · intro s h
    simpa [tangent,accel,sum4,gamma,connection] using g.equation s h Y
  intro s hs
  have n := g.norm s hs
  rw [normFormula] at n
  unfold speed
  linarith

theorem actionJet (a : Ray p 4 x) {s : ℝ} (h : s ∈ Icc 0 4) :
    HasDerivAt (fun t => action (x t)) (rate p s (x s)) s := by
  convert (a.pos _ h).fun_mul (a.vel _ h) using 1
  · rfl
  unfold rate
  ring

theorem rateJet (a : Ray p 4 x) (hp : Differentiable ℝ p)
    {s : ℝ} (h : s ∈ Icc 0 4) :
    HasDerivAt (fun t => rate p t (x t))
      (-4*p s*(x s).1*(x s).2-deriv p s*(x s).1^2) s := by
  convert ((a.vel _ h).fun_pow 2).fun_sub
    ((hp s).hasDerivAt.fun_mul ((a.pos _ h).fun_pow 2)) using 1
  · rfl
  ring

theorem clockJet (a : Ray p 4 x) (b : Ray q 4 y) (m z : ℝ)
    {s : ℝ} (h : s ∈ Icc 0 4) :
    HasDerivAt (path m z x y) (speed p q m x y s) s := by
  have r := (((((((hasDerivAt_id' s).const_mul m).fun_add (actionJet a h)).fun_add
     (actionJet b h)).sub_const (action (x 0))).sub_const (action (y 0))).div_const 2).const_add z
  rw [mul_one] at r
  exact r

theorem trajectory (a : Ray p 4 x) (b : Ray q 4 y) (hp : Differentiable ℝ p)
    (hq : Differentiable ℝ q) (m z : ℝ) :
    Geodesic p q m x y (path m z x y) (speed p q m x y) := by
  refine ⟨a.pos,b.pos,fun _ hs => clockJet a b m z hs,?_,?_⟩
  · intro s h i
    cases i
    · simpa [tangent,accel,sum4,gamma,connection] using hasDerivAt_const s (1:ℝ)
    · have r := (((rateJet a hp h).const_add m).fun_add (rateJet b hq h)).div_const 2
      convert r using 1
      · rfl
      simp [accel,sum4,gamma,connection,U,tangent]
      ring
    · simpa [tangent,accel,sum4,gamma,connection] using a.vel s h
    · simpa [tangent,accel,sum4,gamma,connection] using b.vel s h
  · intro s _
    rw [normFormula,speed]
    ring

theorem Geodesic.increment (g : Geodesic p q m x y v w) :
    v 4=path m (v 0) x y 4 := by
  obtain ⟨a,b,u⟩ := g.rays
  have c (s) (h : s ∈ Icc (0:ℝ) 4) :
      HasDerivAt (fun t => v t - path m (v 0) x y t) 0 s := by
    simpa only [u s h,sub_self] using
      (g.vdot s h).fun_sub (clockJet a b m (v 0) h)
  have t := fixed c (right_mem_Icc.mpr (by norm_num))
  have j : path m (v 0) x y 0=v 0 := by unfold path; ring
  rw [j,sub_self] at t
  exact sub_eq_zero.mp t

end Brinkmann
