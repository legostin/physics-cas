module

public import PhysicsCAS.RosenMetric
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! A real null electromagnetic field in the x polarization. We use
Ric_ij = 2 (F_ik F_j^k - g_ij F²/4), with no cosmological term. -/
@[expose] public section
noncomputable section
namespace Rosen
open Real Axis
set_option maxHeartbeats 3600000

def wave (f : ℝ) : Axis → Axis → ℝ
  | S,X => f
  | X,S => -f
  | _,_ => 0

def raised (a w f : ℝ) (i j : Axis) :=
  sum4 fun k => sum4 fun l => invMetric a w i k*invMetric a w j l*wave f k l

def invariant (a w f : ℝ) :=
  sum4 fun i => sum4 fun j => wave f i j*raised a w f i j

def stress (a w f : ℝ) (i j : Axis) :=
  2*((sum4 fun k => sum4 fun l => wave f i k*invMetric a w k l*wave f j l) -
     metric a w i j*invariant a w f/4)

def field (w e : ℝ → ℝ) (s : ℝ) :=
  radius s * exp (w s) * e s

theorem null (a w f : ℝ) : invariant a w f=0 := by
  simp [invariant,sum4,raised,invMetric,block,wave]

theorem source {a : ℝ} (ha : 0<a) (w e : ℝ) (i j : Axis) :
    stress a w (a*exp w*e) i j=radiation (2*e^2) i j := by
  have id : exp (-(2*w)) = (exp w*exp w)⁻¹ := by
    rw [show -(2*w)= -(w+w) by ring,exp_neg,exp_add]
  cases i <;> cases j <;> simp [stress,null,wave,invMetric,block,sum4,radiation]
  rw [id]
  field_simp

theorem bianchi (f : ℝ → ℝ) (s : ℝ) (i j k : Axis) :
    partialAt i (fun u => wave (f u) j k) s + partialAt j (fun u => wave (f u) k i) s +
      partialAt k (fun u => wave (f u) i j) s = 0 := by
  have n : deriv (fun x => -f x) s = -deriv f s := deriv.neg
  cases i <;> cases j <;> cases k <;> simp [partialAt,wave,n]

/-- The raised field has only v,x components. For any volume density
depending on the clock, the coordinate divergence vanishes. -/
theorem maxwell (a w f vol : ℝ → ℝ) (s : ℝ) (j : Axis) :
    sum4 (fun i => partialAt i (fun u => vol u*raised (a u) (w u) (f u) i j) s)=0 := by
  cases j <;> simp [partialAt,raised,invMetric,block,wave,sum4]

def gamma (w d : ℝ → ℝ) (s : ℝ) := connection (rate s) (w s) (d s)
def tensor (w : ℝ → ℝ) (s : ℝ) := metric (radius s) (w s)

structure Solution (w d e : ℝ → ℝ) : Prop where
  slope : ∀ s, HasDerivAt w (d s) s
  strainRegular : Differentiable ℝ d
  regular : Differentiable ℝ (field w e)
  symmetric : ∀ s i j k, gamma w d s i j k=gamma w d s i k j
  metricConnection : ∀ s i j k,
    partialAt i (fun u => tensor w u j k) s =
      sum4 (fun l => gamma w d s l i j*tensor w s l k+gamma w d s l i k*tensor w s j l)
  closed : ∀ s i j k,
    partialAt i (fun u => wave (field w e u) j k) s +
    partialAt j (fun u => wave (field w e u) k i) s +
    partialAt k (fun u => wave (field w e u) i j) s = 0
  free : ∀ s j, sum4 (fun i => partialAt i (fun u =>
    radius u^4*raised (radius u) (w u) (field w e u) i j) s)=0
  einstein : ∀ s i j,
    ricci (gamma w d) s i j=stress (radius s) (w s) (field w e s) i j

theorem solve {w d e : ℝ → ℝ} (hw : ∀ s, HasDerivAt w (d s) s)
    (hd : Differentiable ℝ d) (he : Differentiable ℝ e)
    (balance : ∀ s, e s^2=1-d s^2) : Solution w d e := by
  have hr : Differentiable ℝ radius := fun s => (lapse s).2.1.differentiableAt
  have u : Differentiable ℝ w := fun s => (hw s).differentiableAt
  refine ⟨hw,hd,(hr.mul u.exp).mul he,
    fun _ => torsion _ _ _,fun s => compatible (lapse s).2.1 (hw s),bianchi _,maxwell _ _ _ _,?_⟩
  intro s i j
  unfold field gamma
  rw [curvature w (lapse s).2.2 (hd s).hasDerivAt,source (lapse s).1,balance]
  ring_nf

variable {w d e : ℝ → ℝ}

theorem reading (h : Solution w d e) (s : ℝ) :
    ricci (gamma w d) s S S/2=1-d s^2 := by
  unfold gamma
  rw [curvature w (lapse s).2.2 (h.strainRegular s).hasDerivAt,radiation]
  ring

theorem necessary (h : Solution w d e) (s : ℝ) : e s^2=1-d s^2 := by
  have r := reading h s
  rw [h.einstein,field,source (lapse s).1,radiation] at r
  linarith

end Rosen
