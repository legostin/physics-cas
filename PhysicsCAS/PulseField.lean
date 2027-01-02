module

public import PhysicsCAS.PulseMetric
public import PhysicsCAS.PulsePair

/-! The null two-form is E(u) du ∧ dx. The determinant of the Brinkmann
metric is −1, so the Maxwell divergence uses unit volume density. -/
@[expose] public section
noncomputable section
namespace Brinkmann
open Rosen (Axis sum4 wave radiation)
open Rosen.Axis
open scoped ContDiff
set_option maxHeartbeats 2200000

def raised (H e : ℝ) (i j : Axis) :=
  sum4 fun k => sum4 fun l => inv H i k*inv H j l*wave e k l

def square (H e : ℝ) :=
  sum4 fun i => sum4 fun j => wave e i j*raised H e i j

def stress (H e : ℝ) (i j : Axis) :=
  2*((sum4 fun k => sum4 fun l => wave e i k*inv H k l*wave e j l) -
    metric H i j*square H e/4)

theorem null (H e : ℝ) : square H e=0 := by
  simp [square,sum4,wave,raised,inv]

theorem source (H e : ℝ) (i j : Axis) :
    stress H e i j=radiation (2*e^2) i j := by
  cases i <;> cases j <;> simp [stress,null,radiation,sum4,wave,inv]
  ring

theorem closed (E : ℝ → ℝ) (u x y : ℝ) (i j k : Axis) :
    D i (fun t _ _ => wave (E t) j k) u x y+
    D j (fun t _ _ => wave (E t) k i) u x y+
    D k (fun t _ _ => wave (E t) i j) u x y=0 := by
  have d : deriv (fun t => -E t) u= -deriv E u := deriv.neg
  cases i <;> cases j <;> cases k <;> simp [D,wave,d]

theorem free (p q E : ℝ → ℝ) (u x y : ℝ) (j : Axis) :
    sum4 (fun i => D i (fun t a b => raised (U p q t a b) (E t) i j) u x y)=0 := by
  cases j <;> simp [D,raised,wave,inv,sum4]

structure Geometry (p q E : ℝ → ℝ) : Prop where
  left : ContDiff ℝ ∞ p
  right : ContDiff ℝ ∞ q
  smooth : ContDiff ℝ ∞ E
  torsion : ∀ u x y i j k, gamma p q u x y i j k=gamma p q u x y i k j
  metricConnection : ∀ u x y i j k, D i (fun t a b => tensor p q t a b j k) u x y=
    sum4 fun l => gamma p q u x y l i j*tensor p q u x y l k+
      gamma p q u x y l i k*tensor p q u x y j l
  bianchi : ∀ u x y i j k, D i (fun t _ _ => wave (E t) j k) u x y+
    D j (fun t _ _ => wave (E t) k i) u x y+
    D k (fun t _ _ => wave (E t) i j) u x y=0
  maxwell : ∀ u x y j,
    sum4 (fun i => D i (fun t a b => raised (U p q t a b) (E t) i j) u x y)=0
  einstein : ∀ u x y i j, ricci p q u x y i j=stress (U p q u x y) (E u) i j
  outside : ∀ t, t≤0 ∨ 4≤t → p t=0 ∧ q t=0 ∧ E t=0

open Pulse (Bump first second field)

theorem train {h : ℝ → ℝ} (b : Bump h) {r z : ℝ} (hr : -1≤r) (hz : 0<z) :
    Geometry (first h r z) (second h r z) (field h r z) := by
  obtain ⟨l,u⟩ := b.reg r z
  exact ⟨l,u,Pulse.fieldSmooth b _ _,fun _ _ _ => symmetric _ _ _,
    compatible (l.differentiable (by simp)) (u.differentiable (by simp)),
    closed _,free _ _ _,fun t x y i j => by
      rw [trace,Pulse.balance b hr hz,source],Pulse.exterior b r z⟩

theorem components {h : ℝ → ℝ} (b : Bump h) (r z x y : ℝ) :
    R (first h r z) (second h r z) (1/2) x y X S X S=z ∧
    R (first h r z) (second h r z) (1/2) x y Y S Y S=z*r := by
  have f := tide (first h r z) (second h r z) (1/2) x y
  rw [f.1,f.2]
  exact b.center r z (by constructor <;> norm_num)

theorem vacuum {h : ℝ → ℝ} (b : Bump h) (z : ℝ) :
    (∀ t, field h (-1) z t=0) ∧
    ∀ u x y i j, ricci (first h (-1) z) (second h (-1) z) u x y i j=0 := by
  refine ⟨fun t => by simp [Pulse.field],?_⟩
  intro u x y i j
  rw [trace,Pulse.power b]
  cases i <;> cases j <;> simp [radiation]

end Brinkmann
