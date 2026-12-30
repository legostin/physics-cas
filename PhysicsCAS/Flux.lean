module

public import PhysicsCAS.FluxGraph
public import PhysicsCAS.Minimum
public import PhysicsCAS.GramFloor
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Sign sectors of the adapted homogeneous potential, and a runaway
direction when both effective mixed fluxes vanish. -/
@[expose] public section
noncomputable section
namespace Flux
open Real FluxClass
set_option maxHeartbeats 1300000

/-- The flux-dependent three squares, in units of the common prefactor. -/
def block (a b c g x y w : ℝ) :=
  ((a-g*w*x)^2 + (b+g*w*y)^2 + (c-g*x*y)^2)/4

theorem both (a b c g x y w : ℝ) :
    block (-a) (-b) c g (-x) (-y) w = block a b c g x y w := by
  unfold block
  ring

theorem reverse (a b c g x y w : ℝ) :
    block (-a) b (-c) g (-x) y w = block a b c g x y w := by
  unfold block
  ring

def lowest (f : ℝ → ℝ → ℝ) (x y : ℝ) :=
  min (min (f x y) (f x (-y))) (min (f (-x) y) (f (-x) (-y)))

theorem lowest_neg (f : ℝ → ℝ → ℝ) (x y : ℝ) :
    lowest f (-x) (-y) = lowest f x y := by
  simp only [lowest,neg_neg]
  rw [min_comm (f (-x) (-y)),min_comm (f x (-y)),min_comm]

theorem mirror_w (a b c g x y w : ℝ) :
    lowest (fun r s => block a b c g r s (-w)) x y =
    lowest (fun r s => block a b c g r s w) x y := by
  rw [←lowest_neg]
  have e : ∀ r s, block a b c g (-r) (-s) (-w) = block a b c g r s w := by
    intros
    unfold block
    ring
  unfold lowest
  simp only [e]

/-- Aligned signs for negative first mixed flux and positive second,
when all the arguments a,b,c,g,x,y,w on the right are nonnegative. -/
def floorValue (a b c g x y w : ℝ) :=
  ((a-g*w*x)^2 + (b-g*w*y)^2 + (c-g*x*y)^2)/4

theorem opposite {a b c g x y w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hg : 0 ≤ g) (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w) :
    lowest (fun r s => block (-a) b c g r s w) x y = floorValue a b c g x y w := by
  have p : 0 ≤ a*g*w*x := by positivity
  have q : 0 ≤ b*g*w*y := by positivity
  have r : 0 ≤ c*g*x*y := by positivity
  unfold lowest
  apply le_antisymm
  · refine (min_le_right _ _).trans ((min_le_right _ _).trans ?_)
    unfold floorValue block
    exact le_of_eq (by ring)
  · refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
    all_goals unfold block floorValue
    all_goals linarith only [p,q,r]

theorem same {a b c g x y w : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hg : 0 ≤ g) (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w) :
    lowest (fun r s => block a b c g r s w) x y =
    floorValue a b c g x y w + min (a*g*w*x) (min (b*g*w*y) (c*g*x*y)) := by
  have p : 0 ≤ a*g*w*x := by positivity
  have q : 0 ≤ b*g*w*y := by positivity
  have r : 0 ≤ c*g*x*y := by positivity
  let z := floorValue a b c g x y w
  have e : lowest (fun i j => block a b c g i j w) x y =
      min (min (z+b*g*w*y) (z+c*g*x*y))
        (min (z+(a*g*w*x+b*g*w*y+c*g*x*y)) (z+a*g*w*x)) := by
    unfold lowest
    congr 2 <;> unfold z floorValue block <;> ring
  rw [e,min_eq_right (by linarith : z+a*g*w*x ≤ z+(a*g*w*x+b*g*w*y+c*g*x*y))]
  rw [min_comm _ (z+a*g*w*x),←min_add_add_left,←min_add_add_left]

theorem emptySlope (r K s : ℝ) :
    HasDerivAt (fun x => r + K*exp (-2*x)) (-2*K*exp (-2*s)) s := by
  convert ((((hasDerivAt_id' s).const_mul (-2)).exp).const_mul K).const_add r using 1
  ring

theorem decreasing (r : ℝ) {K s t : ℝ} (hK : 0<K) (h : s<t) :
    r + K*exp (-2*t) < r + K*exp (-2*s) := by
  exact add_lt_add_right (mul_lt_mul_of_pos_left (exp_lt_exp.mpr (by linarith)) hK) r

theorem negativeSlope {K : ℝ} (h : 0 < K) (s : ℝ) : -2*K*exp (-2*s) < 0 :=
  mul_neg_of_neg_of_pos (by linarith) (exp_pos _)

theorem middle : available ⟨-4,4,4,-4,79856⟩ ∧
    projects ⟨-4,4,4,-4,79856⟩ (-1) 1 79858 := by
  unfold available projects
  decide

end Flux
