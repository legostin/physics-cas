module

public import PhysicsCAS.RosenPeriod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Einstein–Maxwell in the four coordinates (s,v,x,y). All coefficient
functions depend only on s. Compute the connection using metric compatibility
and zero torsion, then contract its curvature. -/
@[expose] public section
noncomputable section
namespace Rosen
open Real
set_option maxHeartbeats 3500000

inductive Axis where | S | V | X | Y
  deriving DecidableEq
open Axis

def sum4 (f : Axis → ℝ) := f S+f V+f X+f Y
def partialAt (i : Axis) (f : ℝ → ℝ) (s : ℝ) := if i=S then deriv f s else 0

def block (o x y : ℝ) : Axis → Axis → ℝ
  | S,V | V,S => o
  | X,X => x
  | Y,Y => y
  | _,_ => 0

def metric (a w : ℝ) := block (-a^2) (a^2*exp (2*w)) (a^2*exp (-2*w))
def invMetric (a w : ℝ) := block (-(1/a^2)) (exp (-2*w)/a^2) (exp (2*w)/a^2)

def connection (h w d : ℝ) : Axis → Axis → Axis → ℝ
  | S,S,S => 2*h
  | V,X,X => exp (2*w)*(h+d)
  | V,Y,Y => exp (-2*w)*(h-d)
  | X,S,X | X,X,S => h+d
  | Y,S,Y | Y,Y,S => h-d
  | _,_,_ => 0

theorem inverse {a : ℝ} (ha : 0<a) (w : ℝ) (i j : Axis) :
    sum4 (fun l => metric a w i l * invMetric a w l j) = if i=j then 1 else 0 := by
  cases i <;> cases j <;>
    simp [metric,block,invMetric,sum4,show -2*w= -(2*w) by ring,exp_neg] <;> field_simp

theorem torsion (h w d : ℝ) (i j k : Axis) :
    connection h w d i j k=connection h w d i k j := by
  cases i <;> cases j <;> cases k <;> rfl

theorem metricSlope {a w : ℝ → ℝ} {h d s : ℝ}
    (ha : HasDerivAt a (h*a s) s) (hw : HasDerivAt w d s) (i j : Axis) :
    deriv (fun u => metric (a u) (w u) i j) s =
      block (-2*h*a s^2) (2*(h+d)*a s^2*exp (2*w s))
        (2*(h-d)*a s^2*exp (-2*w s)) i j := by
  have c := (ha.fun_pow 2).neg
  have x := (ha.fun_pow 2).mul ((hw.const_mul 2).exp)
  have y := (ha.fun_pow 2).mul ((hw.const_mul (-2)).exp)
  cases i <;> cases j <;> simp only [metric,block] <;>
    solve | exact deriv_const _ _ | (convert c.deriv using 1; ring) |
      (convert x.deriv using 1; ring) | (convert y.deriv using 1; ring)

theorem compatible {a w : ℝ → ℝ} {h d s : ℝ}
    (ha : HasDerivAt a (h*a s) s) (hw : HasDerivAt w d s) (i j k : Axis) :
    partialAt i (fun u => metric (a u) (w u) j k) s =
      sum4 (fun l => connection h (w s) d l i j*metric (a s) (w s) l k +
                      connection h (w s) d l i k*metric (a s) (w s) j l) := by
  unfold partialAt
  rw [metricSlope ha hw]
  cases i <;> cases j <;> cases k <;>
    simp [sum4,connection,metric,block] <;> ring

def ricci (g : ℝ → Axis → Axis → Axis → ℝ) (s : ℝ) (i j : Axis) :=
  sum4 fun k =>
    partialAt k (fun u => g u k i j) s - partialAt j (fun u => g u k i k) s +
    sum4 fun l => g s k k l*g s l i j - g s k j l*g s l i k

def radiation (r : ℝ) : Axis → Axis → ℝ
  | S,S => r
  | _,_ => 0

theorem curvature {h d : ℝ → ℝ} (w : ℝ → ℝ) {s b t : ℝ}
    (hh : HasDerivAt h b s) (hd : HasDerivAt d t s) (i j : Axis) :
    ricci (fun u => connection (h u) (w u) (d u)) s i j =
      radiation (2*(h s^2-b-d s^2)) i j := by
  have a : deriv (fun x => h x+d x) s = b+t := (hh.add hd).deriv
  have m : deriv (fun x => h x-d x) s = b-t := (hh.sub hd).deriv
  cases i <;> cases j <;>
    simp [ricci,sum4,partialAt,connection,radiation,a,m]
  ring

def radius (s : ℝ) := 1/cosh s
def rate (s : ℝ) := -sinh s/cosh s
def area (s : ℝ) := radius s ^ 2

theorem lapse (s : ℝ) :
    0<radius s ∧ HasDerivAt radius (rate s*radius s) s ∧
    HasDerivAt rate (rate s^2-1) s := by
  have := cosh_pos s
  refine ⟨by unfold radius; positivity,?_,?_⟩
  · convert (hasDerivAt_const s (1:ℝ)).fun_div (hasDerivAt_cosh s) this.ne' using 1
    · rfl
    unfold rate radius
    field_simp
    ring
  · convert (hasDerivAt_sinh s).neg.fun_div (hasDerivAt_cosh s) this.ne' using 1
    · rfl
    unfold rate
    simp only [Pi.neg_apply]
    field_simp
    ring

end Rosen
