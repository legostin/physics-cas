module

public import PhysicsCAS.PulseRay

/-! A polynomial comparison function gives a finite shooting bracket
even if the tidal coefficient changes sign outside the test window. -/
@[expose] public section
noncomputable section
namespace Pulse
open Set Real
set_option maxHeartbeats 1800000

def arc (a b t : ℝ) := (t-a)*(b-t)
def test (a b t : ℝ) := ((b-a)^2+arc a b t)*arc a b t
def slope (a b t : ℝ) := ((b-a)^2+2*arc a b t)*(a+b-2*t)

theorem testJet (a b t : ℝ) :
    HasDerivAt (test a b) (slope a b t) t ∧
    HasDerivAt (slope a b) (-12*arc a b t) t := by
  have i := hasDerivAt_id' t
  have h : HasDerivAt (arc a b) (a+b-2*t) t := by
    convert (i.sub_const a).fun_mul (i.const_sub b) using 1
    · rfl
    ring
  constructor
  · convert (h.const_add ((b-a)^2)).fun_mul h using 1
    · rfl
    unfold slope
    ring
  · convert ((h.const_mul 2).const_add ((b-a)^2)).fun_mul
      ((i.const_mul 2).const_sub (a+b)) using 1
    · rfl
    unfold arc
    ring

structure Strong (p : ℝ → ℝ) (T a b : ℝ) : Prop where
  lo : 0<a
  span : a<b
  hi : b≤T
  bound : ∀ t ∈ Icc a b, 12≤(b-a)^2*p t

theorem forceZero {p : ℝ → ℝ} {T a b : ℝ} (h : Strong p T a b)
    {v : ℝ → State} (r : Ray p T v) :
    ∃ t ∈ Icc a b, (v t).1≤0 := by
  by_contra! pos
  let w := fun t => (v t).2*test a b t - (v t).1*slope a b t
  have m (t) (ht : t ∈ Icc a b) :
      HasDerivAt w (-((v t).1*(p t*test a b t-12*arc a b t))) t := by
    have u : t ∈ Icc 0 T := ⟨h.lo.le.trans ht.1,ht.2.trans h.hi⟩
    obtain ⟨i,j⟩ := testJet a b t
    convert ((r.vel _ u).fun_mul i).fun_sub ((r.pos _ u).fun_mul j) using 1
    ring
  have down : AntitoneOn w (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t ht => (m t ht).continuousAt.continuousWithinAt)
      (fun t ht => (m t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    have u := interior_subset ht
    have y : 0≤arc a b t := mul_nonneg (sub_nonneg.mpr u.1) (sub_nonneg.mpr u.2)
    have p0 : 0≤p t := by
      by_contra! neg
      linarith [h.bound t u,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (b-a)) neg.le]
    rw [(m t u).deriv]
    apply neg_nonpos.mpr
    apply mul_nonneg (pos _ u).le
    unfold test
    have z := mul_le_mul_of_nonneg_right (h.bound t u) y
    nlinarith [mul_nonneg p0 (sq_nonneg (arc a b t))]
  have A := left_mem_Icc.mpr h.span.le
  have B := right_mem_Icc.mpr h.span.le
  have y := down A B h.span.le
  have z := sub_pos.mpr h.span
  have t : (v b).1*(b-a)^3 ≤ -(v a).1*(b-a)^3 := by
    simp only [w,test,slope,arc] at y
    linarith
  have u := mul_pos (pos a A) (pow_pos z 3)
  have w := mul_pos (pos b B) (pow_pos z 3)
  linarith

end Pulse
