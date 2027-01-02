-- Exact wave and/or sensor certificate. All noise bands are closed.
import PhysicsCAS.Rosen

noncomputable section
namespace Generated
open Rosen Real
set_option maxHeartbeats 14000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false

def curve0 (x : ℝ) := (1 : ℝ) * x^1

def curve1 (x : ℝ) := (0 : ℝ)

def curve2 (x : ℝ) := (1 : ℝ) * x^0

def score (x : ℝ) := min |curve0 x - curve1 x| (min |curve0 x - curve2 x| (|curve1 x - curve2 x|))

private theorem partceiling0 (x : ℝ) (hl : (0 : ℝ)≤x) (hr : x≤(1/2 : ℝ)) :
    score x ≤ (1/2 : ℝ) := by
  have ha : 0≤x-(0 : ℝ) := sub_nonneg.mpr hl
  have hb : 0≤(1/2 : ℝ)-x := sub_nonneg.mpr hr
  have u0 : 0 ≤ (1/2 : ℝ) + (curve0 x - curve1 x) := by
    exact le_trans (by positivity : 0 ≤ (1/2 : ℝ) + (1 : ℝ) * (x - (0 : ℝ))^1) (le_of_eq (by unfold curve0 curve1; ring))
  have u1 : 0 ≤ (1/2 : ℝ) - (curve0 x - curve1 x) := by
    exact le_trans (by positivity : 0 ≤ (0 : ℝ) + (1 : ℝ) * ((1/2 : ℝ) - x)^1) (le_of_eq (by unfold curve0 curve1; ring))
  have pair : |curve0 x - curve1 x| ≤ (1/2 : ℝ) := abs_le.mpr ⟨by linarith,by linarith⟩
  exact (min_le_of_left_le pair)

private theorem partceiling1 (x : ℝ) (hl : (1/2 : ℝ)≤x) (hr : x≤(1 : ℝ)) :
    score x ≤ (1/2 : ℝ) := by
  have ha : 0≤x-(1/2 : ℝ) := sub_nonneg.mpr hl
  have hb : 0≤(1 : ℝ)-x := sub_nonneg.mpr hr
  have u0 : 0 ≤ (1/2 : ℝ) + (curve0 x - curve2 x) := by
    exact le_trans (by positivity : 0 ≤ (0 : ℝ) + (1 : ℝ) * (x - (1/2 : ℝ))^1) (le_of_eq (by unfold curve0 curve2; ring))
  have u1 : 0 ≤ (1/2 : ℝ) - (curve0 x - curve2 x) := by
    exact le_trans (by positivity : 0 ≤ (1/2 : ℝ) + (1 : ℝ) * ((1 : ℝ) - x)^1) (le_of_eq (by unfold curve0 curve2; ring))
  have pair : |curve0 x - curve2 x| ≤ (1/2 : ℝ) := abs_le.mpr ⟨by linarith,by linarith⟩
  exact (min_le_of_right_le (min_le_of_left_le pair))

theorem ceiling :
    ∀ x : ℝ, (0 : ℝ)≤x → x≤(1 : ℝ) → score x≤(1/2 : ℝ) := by
  intro x hl hr
  rcases le_total x (1/2 : ℝ) with t|t
  · exact partceiling0 x hl t
  have h1 := t
  exact partceiling1 x h1 hr

theorem point :
    (0 : ℝ)≤(1/2 : ℝ) ∧ (1/2 : ℝ)≤(1 : ℝ) ∧ (1/2 : ℝ)≤score (1/2 : ℝ) := by
  refine ⟨by norm_num,by norm_num,?_⟩
  unfold score
  exact (le_min (by norm_num [curve0,curve1,abs_of_nonneg,abs_of_nonpos])
    (le_min (by norm_num [curve0,curve2,abs_of_nonneg,abs_of_nonpos])
    (by norm_num [curve1,curve2,abs_of_nonneg,abs_of_nonpos])))

theorem noise :
    (1/2 : ℝ)≤2*(1/4 : ℝ) := by
  norm_num

def ambiguous (x : ℝ) : Prop :=
    (∃ y : ℝ, |y-curve0 x|≤(1/4 : ℝ) ∧ |y-curve1 x|≤(1/4 : ℝ)) ∨
    (∃ y : ℝ, |y-curve0 x|≤(1/4 : ℝ) ∧ |y-curve2 x|≤(1/4 : ℝ)) ∨
    (∃ y : ℝ, |y-curve1 x|≤(1/4 : ℝ) ∧ |y-curve2 x|≤(1/4 : ℝ))

theorem bands :
    ∀ x, ambiguous x ↔ score x ≤ 2*(1/4 : ℝ) := by
  intro x
  simp only [ambiguous,separation,score,min_le_iff]

theorem impossible :
    ∀ x, (0 : ℝ)≤x → x≤(1 : ℝ) → ambiguous x := by
  exact fun x hl hr => (bands x).mpr ((ceiling x hl hr).trans noise)

def rise (x : ℝ) := curve0 x - curve1 x

private theorem monorise : StrictMonoOn rise (Set.Icc (1/4 : ℝ) (3/4 : ℝ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by unfold rise curve0 curve1; fun_prop) ?_
  intro x hx
  have t : x ∈ Set.Icc (1/4 : ℝ) (3/4 : ℝ) := interior_subset hx
  have hl : 0 ≤ x-(1/4 : ℝ) := sub_nonneg.mpr t.1
  have hr : 0 ≤ (3/4 : ℝ)-x := sub_nonneg.mpr t.2
  have der : HasDerivAt rise ((1 : ℝ) * x^0) x := by
    rw [show rise=(fun x : ℝ => (1 : ℝ) * x^1) by funext x; unfold rise curve0 curve1; ring]
    convert (((hasDerivAt_id' x).fun_pow 1).const_mul (1 : ℝ)) using 1
    ring
  rw [der.deriv]
  rw [show ((1 : ℝ) * x^0) = (1 : ℝ) by ring]
  positivity

def fall (x : ℝ) := curve2 x - curve0 x

private theorem monofall : StrictAntiOn fall (Set.Icc (1/4 : ℝ) (3/4 : ℝ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (by unfold fall curve2 curve0; fun_prop) ?_
  intro x hx
  have t : x ∈ Set.Icc (1/4 : ℝ) (3/4 : ℝ) := interior_subset hx
  have hl : 0 ≤ x-(1/4 : ℝ) := sub_nonneg.mpr t.1
  have hr : 0 ≤ (3/4 : ℝ)-x := sub_nonneg.mpr t.2
  have der : HasDerivAt fall ((-1 : ℝ) * x^0) x := by
    rw [show fall=(fun x : ℝ => (1 : ℝ) * x^0 + (-1 : ℝ) * x^1) by funext x; unfold fall curve2 curve0; ring]
    convert ((((hasDerivAt_id' x).fun_pow 0).const_mul (1 : ℝ)).add (((hasDerivAt_id' x).fun_pow 1).const_mul (-1 : ℝ))) using 1
    ring
  rw [der.deriv]
  apply neg_pos.mp
  rw [show -((-1 : ℝ) * x^0) = (1 : ℝ) by ring]
  positivity

private theorem partbound00 (x : ℝ) (hl : (0 : ℝ)≤x) (hr : x≤(1/4 : ℝ)) :
    score x ≤ (1/4 : ℝ) := by
  have ha : 0≤x-(0 : ℝ) := sub_nonneg.mpr hl
  have hb : 0≤(1/4 : ℝ)-x := sub_nonneg.mpr hr
  have u0 : 0 ≤ (1/4 : ℝ) + (curve0 x - curve1 x) := by
    exact le_trans (by positivity : 0 ≤ (1/4 : ℝ) + (1 : ℝ) * (x - (0 : ℝ))^1) (le_of_eq (by unfold curve0 curve1; ring))
  have u1 : 0 ≤ (1/4 : ℝ) - (curve0 x - curve1 x) := by
    exact le_trans (by positivity : 0 ≤ (0 : ℝ) + (1 : ℝ) * ((1/4 : ℝ) - x)^1) (le_of_eq (by unfold curve0 curve1; ring))
  have pair : |curve0 x - curve1 x| ≤ (1/4 : ℝ) := abs_le.mpr ⟨by linarith,by linarith⟩
  exact (min_le_of_left_le pair)

theorem bound0 :
    ∀ x : ℝ, (0 : ℝ)≤x → x≤(1/4 : ℝ) → score x≤(1/4 : ℝ) := by
  intro x hl hr
  exact partbound00 x hl hr

private theorem partbound10 (x : ℝ) (hl : (3/4 : ℝ)≤x) (hr : x≤(1 : ℝ)) :
    score x ≤ (1/4 : ℝ) := by
  have ha : 0≤x-(3/4 : ℝ) := sub_nonneg.mpr hl
  have hb : 0≤(1 : ℝ)-x := sub_nonneg.mpr hr
  have u0 : 0 ≤ (1/4 : ℝ) + (curve0 x - curve2 x) := by
    exact le_trans (by positivity : 0 ≤ (0 : ℝ) + (1 : ℝ) * (x - (3/4 : ℝ))^1) (le_of_eq (by unfold curve0 curve2; ring))
  have u1 : 0 ≤ (1/4 : ℝ) - (curve0 x - curve2 x) := by
    exact le_trans (by positivity : 0 ≤ (1/4 : ℝ) + (1 : ℝ) * ((1 : ℝ) - x)^1) (le_of_eq (by unfold curve0 curve2; ring))
  have pair : |curve0 x - curve2 x| ≤ (1/4 : ℝ) := abs_le.mpr ⟨by linarith,by linarith⟩
  exact (min_le_of_right_le (min_le_of_left_le pair))

theorem bound1 :
    ∀ x : ℝ, (3/4 : ℝ)≤x → x≤(1 : ℝ) → score x≤(1/4 : ℝ) := by
  intro x hl hr
  exact partbound10 x hl hr

theorem best :
    ∃ z ∈ Set.Ioo (1/4 : ℝ) (3/4 : ℝ), z ∈ Set.Ioo (0 : ℝ) (1 : ℝ) ∧
    rise z=fall z ∧ score z=rise z ∧
    (∀ t ∈ Set.Icc (1/4 : ℝ) (3/4 : ℝ), rise t=fall t → t=z) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) (1 : ℝ), t≠z → score t<score z := by
  apply isolatedPeak (x:=(1/2 : ℝ)) (by norm_num) (by norm_num)
    (by constructor <;> norm_num)
    (by unfold rise curve0 curve1; fun_prop)
    (by unfold fall curve2 curve0; fun_prop) monorise monofall
    (by norm_num [rise,fall,curve0,curve1,curve2])
    (by norm_num [rise,fall,curve0,curve1,curve2])
  · intro x hx
    have hrise : 0<rise x := lt_of_lt_of_le
      (by norm_num [rise,curve0,curve1,curve2] : 0<rise (1/4 : ℝ))
      (monorise.monotoneOn ⟨le_rfl,by norm_num⟩ hx hx.1)
    have hfall : 0<fall x := lt_of_lt_of_le
      (by norm_num [fall,curve0,curve1,curve2] : 0<fall (3/4 : ℝ))
      (monofall.antitoneOn hx ⟨by norm_num,le_rfl⟩ hx.2)
    rw [min_comm]
    have eq := adjacent (curve2 x) (curve0 x) (curve1 x) hfall hrise
    rw [abs_sub_comm (curve2 x) (curve0 x)] at eq
    rw [abs_sub_comm (curve2 x) (curve1 x)] at eq
    rw [min_comm (|curve1 x - curve2 x|) (|curve0 x - curve1 x|)] at eq
    rw [min_left_comm (|curve0 x - curve2 x|) (|curve0 x - curve1 x|)] at eq
    exact eq
  · intro y hy h
    have t : score y ≤ (1/4 : ℝ) := h.elim (bound0 y hy.1) (fun p => bound1 y p hy.2)
    exact lt_of_le_of_lt t (lt_of_lt_of_le (by norm_num : (1/4 : ℝ) < (1/2 : ℝ)) point.2.2)

theorem constraints :
    (∀ x : ℝ, (0 : ℝ)≤x → x≤(1 : ℝ) → score x≤(1/2 : ℝ)) ∧
    ((0 : ℝ)≤(1/2 : ℝ) ∧ (1/2 : ℝ)≤(1 : ℝ) ∧ (1/2 : ℝ)≤score (1/2 : ℝ)) ∧
    ((1/2 : ℝ)≤2*(1/4 : ℝ)) ∧
    (∀ x, ambiguous x ↔ score x ≤ 2*(1/4 : ℝ)) ∧
    (∀ x, (0 : ℝ)≤x → x≤(1 : ℝ) → ambiguous x) ∧
    (∀ x : ℝ, (0 : ℝ)≤x → x≤(1/4 : ℝ) → score x≤(1/4 : ℝ)) ∧
    (∀ x : ℝ, (3/4 : ℝ)≤x → x≤(1 : ℝ) → score x≤(1/4 : ℝ)) ∧
    (∃ z ∈ Set.Ioo (1/4 : ℝ) (3/4 : ℝ), z ∈ Set.Ioo (0 : ℝ) (1 : ℝ) ∧
    rise z=fall z ∧ score z=rise z ∧
    (∀ t ∈ Set.Icc (1/4 : ℝ) (3/4 : ℝ), rise t=fall t → t=z) ∧
    ∀ t ∈ Set.Icc (0 : ℝ) (1 : ℝ), t≠z → score t<score z) :=
  ⟨ceiling, point, noise, bands, impossible, bound0, bound1, best⟩

end Generated

#print axioms Generated.constraints
#print axioms Rosen.inverse
#print axioms Rosen.torsion
#print axioms Rosen.compatible
#print axioms Rosen.curvature
#print axioms Rosen.solve
#print axioms Rosen.necessary
#print axioms Rosen.firstIntegrals
#print axioms Rosen.velocity
#print axioms Rosen.tracks
#print axioms Rosen.initial
#print axioms Rosen.readout
#print axioms Rosen.transfer
#print axioms Rosen.threshold
#print axioms Rosen.meanValue
#print axioms Rosen.allCounts
#print axioms Rosen.distinct
#print axioms Rosen.unfoldClock
#print axioms Rosen.convertStep
#print axioms Rosen.geodesic
#print axioms Rosen.trajectory
#print axioms Rosen.crossing
#print axioms Rosen.stage
#print axioms Rosen.focusing
#print axioms Rosen.prediction
#print axioms Rosen.separation
#print axioms Rosen.adjacent
#print axioms Rosen.isolatedPeak
