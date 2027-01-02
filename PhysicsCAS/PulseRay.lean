module

public import PhysicsCAS.LinearFlow
public import Mathlib.Tactic.LinearCombination

/-! Scalar Jacobi equations with a real, possibly signed, tidal profile.
Construct a fundamental system, prove its Wronskian is one and recover
the state of every trajectory by scalar operations. -/
@[expose] public section
noncomputable section
namespace Pulse
open Function Set Real
set_option maxHeartbeats 1800000

abbrev State := ℝ × ℝ

def drift (p : ℝ) (v : State) : State := (v.2,-p*v.1)

structure Ray (p : ℝ → ℝ) (T : ℝ) (u : ℝ → State) : Prop where
  pos : ∀ t ∈ Icc 0 T, HasDerivAt (fun s => (u s).1) (u t).2 t
  vel : ∀ t ∈ Icc 0 T, HasDerivAt (fun s => (u s).2) (-p t*(u t).1) t

def scale (p : ℝ → ℝ) (z t : ℝ) := z*p t

variable {p : ℝ → ℝ} {T : ℝ} {u v : ℝ → State}

theorem rays (hp : Continuous p) (hT : 0≤T) (r : State) :
    ∃ y : ℝ → ℝ → State, Continuous (uncurry y) ∧ (∀ z, y z 0=r) ∧
      ∀ z ∈ Icc (0:ℝ) 1, Ray (scale p z) T (y z) := by
  obtain ⟨K,m⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=T)).exists_bound_of_continuousOn
    hp.continuousOn
  have b : LinearFlow.Control (fun z t => drift (scale p z t)) (max 1 K) T := by
    refine ⟨lt_of_lt_of_le zero_lt_one (le_max_left _ _),hT,?_,?_⟩
    · unfold drift scale
      fun_prop
    intro z hz t ht x y
    have zz : |z*p t| ≤ max 1 K := by
      rw [abs_mul,abs_of_nonneg hz.1]
      apply le_trans _ (le_max_right _ _)
      exact (mul_le_of_le_one_left (abs_nonneg _) hz.2).trans
        (by simpa [Real.norm_eq_abs] using m t ht)
    have a : 1≤max (1:ℝ) K := le_max_left _ _
    simp only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,drift,scale]
    refine max_le ?_ ?_
    · exact (le_max_right _ _).trans
        (le_mul_of_one_le_left (le_trans (abs_nonneg _) (le_max_right _ _)) a)
    · rw [←mul_sub,abs_mul,abs_neg]
      exact mul_le_mul zz (le_max_left _ _) (abs_nonneg _)
        (zero_le_one.trans a)
  obtain ⟨y,c,i,d⟩ := LinearFlow.solve b r
  refine ⟨y,c,i,fun z hz => ⟨?_,?_⟩⟩
  · intro t ht
    exact (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (d z hz t ht)
  · intro t ht
    exact (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (d z hz t ht)

theorem fixed {g : ℝ → ℝ} (h : ∀ t ∈ Icc 0 T, HasDerivAt g 0 t)
    {t : ℝ} (ht : t ∈ Icc 0 T) : g t=g 0 := by
  have q := intervalIntegral.integral_eq_sub_of_hasDerivAt (f':=fun _ : ℝ => (0:ℝ))
    (f:=g) (a:=0) (b:=t) (fun x hx =>
      h x (by rw [uIcc_of_le ht.1] at hx; exact ⟨hx.1,hx.2.trans ht.2⟩))
    (continuous_const.intervalIntegrable _ _)
  exact sub_eq_zero.mp (q.symm.trans intervalIntegral.integral_zero)

def wr (x y : State) := x.1*y.2-x.2*y.1

theorem wronskian (a : Ray p T u) (b : Ray p T v)
    {t : ℝ} (ht : t ∈ Icc 0 T) : wr (u t) (v t)=wr (u 0) (v 0) := by
  apply fixed (g:=fun s => wr (u s) (v s)) _ ht
  intro s hs
  convert ((a.pos s hs).mul (b.vel s hs)).sub ((a.vel s hs).mul (b.pos s hs)) using 1
  · rfl
  ring

@[ext] structure Mat where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def Mat.det (m : Mat) := m.a*m.d-m.b*m.c
def Mat.tr (m : Mat) := m.a+m.d
def Mat.run (m : Mat) (r : State) : State := (m.a*r.1+m.b*r.2,m.c*r.1+m.d*r.2)
def Mat.mul (m n : Mat) : Mat :=
  ⟨m.a*n.a+m.b*n.c,m.a*n.b+m.b*n.d,m.c*n.a+m.d*n.c,m.c*n.b+m.d*n.d⟩

def cols (u v : State) : Mat := ⟨u.1,v.1,u.2,v.2⟩

structure Frame (p : ℝ → ℝ) (T : ℝ) (u v : ℝ → State) : Prop where
  first : Ray p T u
  second : Ray p T v
  left : u 0=(1,0)
  right : v 0=(0,1)

theorem Frame.unit (h : Frame p T u v) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (cols (u t) (v t)).det=1 := by
  have a := wronskian h.first h.second ht
  rw [h.left,h.right] at a
  simp only [wr] at a
  unfold Mat.det cols
  dsimp
  linarith

theorem Frame.carry (h : Frame p T u v) {y : ℝ → State} (a : Ray p T y)
    {t : ℝ} (ht : t ∈ Icc 0 T) : y t=(cols (u t) (v t)).run (y 0) := by
  have l := wronskian a h.second ht
  have r := wronskian h.first a ht
  have m := h.unit ht
  rw [h.left] at r
  rw [h.right] at l
  simp only [wr,cols,Mat.det] at l r m
  apply Prod.ext <;> simp only [Mat.run,cols]
  · linear_combination (u t).1*l + (v t).1*r - (y t).1*m
  · linear_combination (u t).2*l + (v t).2*r - (y t).2*m

structure Family (p : ℝ → ℝ) (T : ℝ) where
  u : ℝ → ℝ → State
  v : ℝ → ℝ → State
  uc : Continuous (uncurry u)
  vc : Continuous (uncurry v)
  frame : ∀ z ∈ Icc (0:ℝ) 1, Frame (scale p z) T (u z) (v z)

theorem family (hp : Continuous p) (hT : 0≤T) : Nonempty (Family p T) := by
  obtain ⟨u,c,i,a⟩ := rays hp hT (1,0)
  obtain ⟨v,d,j,b⟩ := rays hp hT (0,1)
  exact ⟨⟨u,v,c,d,fun z hz => ⟨a z hz,b z hz,i z,j z⟩⟩⟩

end Pulse
