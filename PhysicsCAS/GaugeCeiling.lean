module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-! An upper bound for the wall zero-mode coupling in the leading
twist-four potential. The value of the winding sum can be arbitrary.
All three shears and the wall amplitude can be nonzero. -/
@[expose] public section
noncomputable section
namespace GaugeCeiling
open Real
set_option maxHeartbeats 2200000

def charge := (2*π)^3
def bend (X Y F : ℝ) := 4*F/(X*Y)
def magnetic (U V F Z : ℝ) := 8*charge/(U*V*F*Z)
def gaugeSq (X Y U V F W : ℝ) := 8*(2*π)^7/(X*Y*U*V*F*W)
def planckSq (X Y U V F W Z : ℝ) := X*Y*U*V*F*W*Z/(8*(2*π)^8)
def product5 (U V F W Z : ℝ) := U^2*V^2*F^3*W*Z

/-- Terms that scale as t² at X ↦ X/t, dₓ ↦ t dₓ. The square
containing the curvature is kept separate. -/
def cost (X Y U V F W Z dx dy dw b n G : ℝ) :=
  let g := magnetic U V F Z
  (g^2*dx^2 + (charge*n/(X*V*W*Z)-g*dw*dx)^2 +
      (charge*(G+16*b^2)/(X*Y*F*Z)-g*dx*dy)^2)/4 +
  2*charge/Z*(1/(3*(X*U)^2)+16*b^2/(X*Y)^2)

/-- All other terms except the curvature square. D can be any function
of (U,V,F,W,Z,dw), held fixed on this path. -/
def rest (Y U V F W Z dy dw n D : ℝ) :=
  let g := magnetic U V F Z
  (g^2*(dy^2+dw^2)+(charge*n/(Y*U*W*Z)+g*dw*dy)^2)/4-D

def density (X Y U V F W Z dx dy dw b n m G D : ℝ) :=
  (bend X Y F-magnetic U V F Z)^2/4 +
  cost X Y U V F W Z dx dy dw b n G + rest Y U V F W Z dy dw m D

/-- Einstein-frame energy relative to the initial positive volume factor. -/
def path (X Y U V F W Z dx dy dw b n m G D t : ℝ) :=
  t*density (X/t) Y U V F W Z (t*dx) dy dw b n m G D

def cubic (a l p r t : ℝ) := t*((t*a-l)^2/4 + t^2*p+r)

theorem poly (X Y U V F W Z dx dy dw b n m G D : ℝ) :
    path X Y U V F W Z dx dy dw b n m G D =
    cubic (bend X Y F) (magnetic U V F Z)
      (cost X Y U V F W Z dx dy dw b n G) (rest Y U V F W Z dy dw m D) := by
  funext t
  have e (x y z : ℝ) : x/(y/t*z) = t*(x/(y*z)) := by
    simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
    ring
  have d (x y z : ℝ) : x/(y/t*z)^2 = t^2*(x/(y*z)^2) := by
    simp only [div_eq_mul_inv,← inv_pow,mul_inv_rev,inv_inv]
    ring
  have u : 1/(3*(X/t*U)^2) = t^2*(1/(3*(X*U)^2)) := by
    simp only [div_eq_mul_inv,← inv_pow,mul_inv_rev,inv_inv]
    ring
  simp only [path,density,cubic,bend,cost, mul_assoc (X/t),mul_assoc X, e,d,u]
  ring

theorem slope (a l p r : ℝ) :
    HasDerivAt (cubic a l p r) (cubic a l p r 1 + a*(a-l)/2 + 2*p) 1 := by
  have d := hasDerivAt_id' (1:ℝ)
  have h := d.mul ((((((d.mul_const a).sub_const l).pow 2).div_const 4).add
    ((d.pow 2).mul_const p)).add_const r)
  convert h using 1
  · funext t
    rfl
  · simp only [cubic,Pi.add_apply,Pi.pow_apply]
    ring

theorem charge_pos : 0 < charge := by unfold charge; positivity

variable {X Y U V F W Z : ℝ}

theorem paid (hX : 0<X) (hU : 0<U) (hZ : 0<Z)
    (Y V F W dx dy dw b n G : ℝ) :
    0 < cost X Y U V F W Z dx dy dw b n G := by
  have := charge_pos
  unfold cost
  dsimp
  positivity

theorem below {a l p r : ℝ} (ha : 0<a) (hp : 0<p)
    (energy : 0 ≤ cubic a l p r 1) (stat : deriv (cubic a l p r) 1 = 0) :
    a<l := by
  rw [(slope a l p r).deriv] at stat
  by_contra! bad
  linarith [mul_nonneg ha.le (sub_nonneg.mpr bad)]

theorem balance (hX : 0<X) (hY : 0<Y) (hU : 0<U) (hF : 0<F) (hZ : 0<Z)
    (V W dx dy dw b n m G D : ℝ)
    (en : 0 ≤ path X Y U V F W Z dx dy dw b n m G D 1)
    (stat : deriv (path X Y U V F W Z dx dy dw b n m G D) 1 = 0) :
    bend X Y F < magnetic U V F Z := by
  rw [poly] at en stat
  exact below (by unfold bend; positivity) (paid hX hU hZ Y V F W dx dy dw b n G) en stat

theorem compactify (hx : 0<X) (hy : 0<Y) (hu : 0<U) (hv : 0<V)
    (hf : 0<F) (hw : 0<W) (Z : ℝ) :
    gaugeSq X Y U V F W * planckSq X Y U V F W Z = Z/(2*π) := by
  unfold gaugeSq planckSq
  have := Real.pi_pos
  field_simp

theorem cancellation (hx : 0<X) (hy : 0<Y) (hu : 0<U) (hv : 0<V)
    (hf : 0<F) (hw : 0<W) (hz : 0<Z) :
    gaugeSq X Y U V F W * product5 U V F W Z =
      16*(2*π)^10*(bend X Y F/magnetic U V F Z) := by
  unfold gaugeSq product5 bend magnetic charge
  have := Real.pi_pos
  field_simp
  ring

theorem ceiling (hx : 0<X) (hy : 0<Y) (hu : 0<U) (hv : 0<V)
    (hf : 0<F) (hw : 0<W) (hz : 0<Z)
    (cmp : bend X Y F < magnetic U V F Z) :
    gaugeSq X Y U V F W * product5 U V F W Z < 16*(2*π)^10 := by
  rw [cancellation hx hy hu hv hf hw hz]
  have hp : 0 < magnetic U V F Z := by unfold magnetic; have := charge_pos; positivity
  exact mul_lt_of_lt_one_right (by positivity) ((div_lt_one hp).mpr cmp)

theorem atMinimum (hx : 0<X) (hy : 0<Y) (hu : 0<U) (hv : 0<V)
    (hf : 0<F) (hw : 0<W) (hz : 0<Z) (dx dy dw b n m G D : ℝ)
    (en : 0 ≤ path X Y U V F W Z dx dy dw b n m G D 1)
    (minimum : IsLocalMin (path X Y U V F W Z dx dy dw b n m G D) 1) :
    gaugeSq X Y U V F W * product5 U V F W Z < 16*(2*π)^10 :=
  ceiling hx hy hu hv hf hw hz
    (balance hx hy hu hf hz V W dx dy dw b n m G D en minimum.deriv_eq_zero)

theorem large {s : ℝ} (hs : 0<s) (u : s ≤ U) (v : s ≤ V) (f : s ≤ F) (w : s ≤ W) (z : s ≤ Z) :
    s^9 ≤ product5 U V F W Z := by
  rw [show s^9 = s^2*s^2*s^3*s*s by ring]
  unfold product5
  have : 0 < F := hs.trans_le f
  have : 0 < W := hs.trans_le w
  gcongr

theorem twenty {g : ℝ}
    (u : 20 ≤ U) (v : 20 ≤ V) (f : 20 ≤ F) (w : 20 ≤ W) (z : 20 ≤ Z)
    (bound : g^2 * product5 U V F W Z < 16*(2*π)^10) :
    g < 55/1000 := by
  have lo := mul_le_mul_of_nonneg_left (large (by norm_num) u v f w z) (sq_nonneg g)
  have hi : 16*(2*π)^10 < 16*(2*(3.1416:ℝ))^10 := by gcongr; exact pi_lt_d4
  by_contra! h
  have hi' : (55/1000:ℝ)^2 ≤ g^2 := by gcongr
  linarith

end GaugeCeiling
