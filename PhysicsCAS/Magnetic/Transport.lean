module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
Quadratic first integrals of the unit mass planar magnetic flow.
Mechanical momenta have bracket {P,Q} = -B. All equations below follow
from a pointwise first derivative in the direction of the dynamical vector field.
-/

@[expose] public section
noncomputable section
namespace PhysicsCAS.Magnetic

open scoped ContDiff Topology

abbrev Plane := ℝ × ℝ
abbrev Scalar := Plane → ℝ
abbrev SmoothAt (f : Scalar) (z : Plane) := ContDiffAt ℝ ∞ f z

def X : Plane := (1, 0)
def Y : Plane := (0, 1)
def D (v : Plane) (f : Scalar) (z : Plane) : ℝ := fderiv ℝ f z v

theorem D_components (f : Scalar) (z : Plane) (p q : ℝ) :
    D (p,q) f z = p * D X f z + q * D Y f z := by
  have hv : (p,q) = p • X + q • Y := by ext <;> simp [X, Y]
  simp only [D, hv, map_add, map_smul, smul_eq_mul]

structure Quadratic where
  A : Scalar
  T : Scalar
  C : Scalar
  u : Scalar
  v : Scalar
  m : Scalar

def Quadratic.value (I : Quadratic) (z : Plane) (p q : ℝ) : ℝ :=
  I.A z * (p * p) + I.T z * (p * q) + I.C z * (q * q) + I.u z * p + I.v z * q + I.m z

structure RegularAt (I : Quadratic) (z : Plane) : Prop where
  A : SmoothAt I.A z
  T : SmoothAt I.T z
  C : SmoothAt I.C z
  u : SmoothAt I.u z
  v : SmoothAt I.v z
  m : SmoothAt I.m z

/-- Tangent line at one phase point. No finite integration step is taken. -/
def probe (I : Quadratic) (B W : Scalar) (z : Plane) (p q t : ℝ) : ℝ :=
  I.value (z + t • (p,q)) (p + t * (-D X W z - B z * q)) (q + t * (-D Y W z + B z * p))

structure IntegralOn (I : Quadratic) (B W : Scalar) (U : Set Plane) : Prop where
  regular : ∀ z ∈ U, RegularAt I z
  invariant : ∀ z ∈ U, ∀ p q : ℝ, HasDerivAt (probe I B W z p q) 0 0

/-- Coefficients of a cubic in two variables, grouped by total degree. -/
structure Cubic where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  e : ℝ
  f : ℝ
  g : ℝ
  h : ℝ
  i : ℝ
  j : ℝ

def Cubic.eval (r : Cubic) (p q : ℝ) : ℝ :=
  r.a + r.b*p + r.c*q + r.d*p^2 + r.e*p*q + r.f*q^2 +
  r.g*p^3 + r.h*p^2*q + r.i*p*q^2 + r.j*q^3

structure Cubic.Vanishes (r : Cubic) : Prop where
  a : r.a = 0
  b : r.b = 0
  c : r.c = 0
  d : r.d = 0
  e : r.e = 0
  f : r.f = 0
  g : r.g = 0
  h : r.h = 0
  i : r.i = 0
  j : r.j = 0

/-- Ten exact evaluations suffice for every real cubic. -/
theorem Cubic.interpolate (r : Cubic) (hr : ∀ p q, r.eval p q = 0) : r.Vanishes := by
  unfold eval at hr
  have h0 := hr 0 0
  have h1 := hr 1 0
  have h2 := hr (-1) 0
  have h3 := hr 2 0
  have h4 := hr 0 1
  have h5 := hr 0 (-1)
  have h6 := hr 0 2
  have h7 := hr 1 1
  have h8 := hr 1 (-1)
  have h9 := hr (-1) 1
  constructor
  · linear_combination h0
  · linear_combination h1 - h0/2 - h2/3 - h3/6
  · linear_combination h4 - h0/2 - h5/3 - h6/6
  · linear_combination (h1 + h2)/2 - h0
  · linear_combination (h1 + h2 + h4 + h5 - h8 - h9)/2 - h0
  · linear_combination (h4 + h5)/2 - h0
  · linear_combination (h0 - h1)/2 + (h3 - h2)/6
  · linear_combination h0 - h4 + (h7 + h9 - h1 - h2)/2
  · linear_combination h0 - h1 + (h7 + h8 - h4 - h5)/2
  · linear_combination (h0 - h4)/2 + (h6 - h5)/6

/-- The ten determining equations, from degree zero to the Killing equations. -/
def coefficients (I : Quadratic) (B W : Scalar) (z : Plane) : Cubic :=
  { a := -(I.u z * D X W z + I.v z * D Y W z)
    b := D X I.m z + B z * I.v z - 2 * I.A z * D X W z - I.T z * D Y W z
    c := D Y I.m z - B z * I.u z - I.T z * D X W z - 2 * I.C z * D Y W z
    d := D X I.u z + I.T z * B z
    e := D Y I.u z + D X I.v z - 2 * (I.A z - I.C z) * B z
    f := D Y I.v z - I.T z * B z
    g := D X I.A z
    h := D Y I.A z + D X I.T z
    i := D Y I.T z + D X I.C z
    j := D Y I.C z }

private theorem along {f : Scalar} {z : Plane} (hf : SmoothAt f z) (v : Plane) :
    HasDerivAt (fun t : ℝ => f (z + t • v)) (D v f z) 0 := by
  have hv : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add z
  have hd : DifferentiableAt ℝ f (z + (0 : ℝ) • v) := by
    simpa using hf.differentiableAt (by simp)
  simpa [D, Function.comp_def] using hd.hasFDerivAt.comp_hasDerivAt 0 hv

theorem transport {I : Quadratic} {z : Plane} (h : RegularAt I z) (B W : Scalar)
    (p q : ℝ) : HasDerivAt (probe I B W z p q) ((coefficients I B W z).eval p q) 0 := by
  have hp := ((hasDerivAt_id' (0 : ℝ)).mul_const (-D X W z - B z * q)).const_add p
  have hq := ((hasDerivAt_id' (0 : ℝ)).mul_const (-D Y W z + B z * p)).const_add q
  have hA := (along h.A (p,q)).mul (hp.mul hp)
  have hT := (along h.T (p,q)).mul (hp.mul hq)
  have hC := (along h.C (p,q)).mul (hq.mul hq)
  have hu := (along h.u (p,q)).mul hp
  have hv := (along h.v (p,q)).mul hq
  have hd := (((((hA.add hT).add hC).add hu).add hv).add (along h.m (p,q)))
  convert hd using 1 <;> try rfl
  simp only [Cubic.eval, coefficients, D_components, Pi.mul_apply, zero_smul,
    add_zero, zero_mul, one_mul]
  ring

theorem IntegralOn.equations {I : Quadratic} {B W : Scalar} {U : Set Plane}
    (h : IntegralOn I B W U) {z : Plane} (hz : z ∈ U) : (coefficients I B W z).Vanishes :=
  Cubic.interpolate _ fun p q =>
    (transport (h.regular z hz) B W p q).unique (h.invariant z hz p q)

end PhysicsCAS.Magnetic
