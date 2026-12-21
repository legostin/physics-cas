module

public import Physlib.Units.LTMCTDimensionBase
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
A small calculus of dimensioned expressions along a trajectory.
A signal carries both a numerical derivative and its correctness witness.
The interval is explicit: trajectories need not be globally defined solutions.
-/
@[expose] public section
noncomputable section
namespace PhysicsCAS
open Dimension

abbrev Dim := Dimension LTMCTDimensionBase
abbrev velocityDim := L𝓭 * T𝓭⁻¹
abbrev forceDim := M𝓭 * velocityDim * T𝓭⁻¹

structure Signal (I : Set ℝ) (d : Dim) where
  value : ℝ → ℝ
  rate : ℝ → ℝ
  derivative : ∀ t ∈ I, HasDerivAt value (rate t) t

namespace Signal
variable {I : Set ℝ} {d e : Dim}

def param (dim : Dim) (a : ℝ) : Signal I dim :=
  ⟨fun _ => a, fun _ => 0, fun t _ => hasDerivAt_const t a⟩

def plus (a b : Signal I d) : Signal I d :=
  ⟨fun t => a.value t + b.value t, fun t => a.rate t + b.rate t,
    fun t ht => (a.derivative t ht).add (b.derivative t ht)⟩

-- Infer the factors first. A target dimension can factor in many ways.
@[elab_without_expected_type]
def times (a : Signal I d) (b : Signal I e) : Signal I (d * e) :=
  ⟨fun t => a.value t * b.value t, fun t => a.rate t * b.value t + a.value t * b.rate t,
    fun t ht => (a.derivative t ht).mul (b.derivative t ht)⟩

def scale (c : ℝ) (a : Signal I d) : Signal I d :=
  ⟨fun t => c * a.value t, fun t => c * a.rate t,
    fun t ht => (a.derivative t ht).const_mul c⟩

-- Check intermediate products against a compact exponent tuple. This identity
-- requires definitional equality of dimensions and cannot change a unit.
def typed (d : Dim) (s : Signal I d) : Signal I d := s

-- Differentiate the geometric constraint locally on the solution interval.
theorem inverseRadiusRate (x y : Signal I L𝓭) (rho : Signal I L𝓭⁻¹)
    (ho : IsOpen I)
    (hr : ∀ t ∈ I, rho.value t ^ 2 * (x.value t ^ 2 + y.value t ^ 2) = 1)
    {t : ℝ} (ht : t ∈ I) :
    rho.rate t = -(rho.value t ^ 3) * (x.value t * x.rate t + y.value t * y.rate t) := by
  simp only [sq] at hr
  have hd := ((rho.derivative t ht).mul (rho.derivative t ht)).mul
    (((x.derivative t ht).mul (x.derivative t ht)).add ((y.derivative t ht).mul (y.derivative t ht)))
  have he : (fun s => rho.value s * rho.value s * (x.value s * x.value s + y.value s * y.value s))
      =ᶠ[nhds t] fun _ => (1 : ℝ) :=
    Filter.eventually_of_mem (ho.mem_nhds ht) hr
  have hz := hd.unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq he)
  simp only [Pi.mul_apply, Pi.add_apply] at hz
  linear_combination (rho.value t / 2) * hz - rho.rate t * hr t ht

theorem conserved (a : Signal I d) (ho : IsOpen I) (hc : IsPreconnected I)
    (hz : ∀ t ∈ I, a.rate t = 0) {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    a.value s = a.value t := by
  apply ho.is_const_of_deriv_eq_zero hc _ _ hs ht
  · exact fun u hu => (a.derivative u hu).differentiableAt.differentiableWithinAt
  · exact fun u hu => (a.derivative u hu).deriv.trans (hz u hu)

end Signal

namespace Phase

-- A line through the given point with prescribed tangent. Only its first
-- derivative at zero is used. It need not be a solution of the dynamics.
def probe (d : Dim) (a b : ℝ) : Signal Set.univ d :=
  ⟨fun t => a + t * b, fun _ => b, fun t _ => by
    simpa using ((hasDerivAt_id' t).mul_const b).const_add a⟩

structure Differential where
  val : ℝ
  dx : ℝ
  dy : ℝ
  dvx : ℝ
  dvy : ℝ

def sample {d : Dim} (f : ℝ → ℝ → ℝ → ℝ → Signal Set.univ d) : Differential :=
  ⟨(f 0 0 0 0).value 0, (f 1 0 0 0).rate 0, (f 0 1 0 0).rate 0,
    (f 0 0 1 0).rate 0, (f 0 0 0 1).rate 0⟩

-- Mechanical momenta are m v. For a perpendicular magnetic field
-- B includes the charge and {m vx, m vy} = B.
def bracket (m B : ℝ) (f g : Differential) : ℝ :=
  (f.dx*g.dvx - f.dvx*g.dx + f.dy*g.dvy - f.dvy*g.dy) / m +
    B * (f.dvx*g.dvy - f.dvy*g.dvx) / m^2

end Phase
end PhysicsCAS
