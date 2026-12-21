module

public import PhysicsCAS.Magnetic.Transport

/-!
Compatibility of the determining equations for planar magnetic motion.
All derivatives are Fréchet derivatives evaluated on fixed coordinate vectors.
The arguments are local on an arbitrary open domain, including a punctured plane.
-/

@[expose] public section
noncomputable section
namespace PhysicsCAS.Magnetic

open scoped ContDiff Topology
open Filter

variable {z : Plane} {f g B W : Scalar} {U : Set Plane} {I J : Quadratic}

theorem smooth_D (hf : SmoothAt f z) (v : Plane) : SmoothAt (D v f) z :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem D_congr (v : Plane) (h : f =ᶠ[𝓝 z] g) : D v f z = D v g z := by
  unfold D
  rw [h.fderiv_eq]

theorem D_eventually (v : Plane) (h : f =ᶠ[𝓝 z] g) : D v f =ᶠ[𝓝 z] D v g :=
  h.eventuallyEq_nhds.mono fun _ he => D_congr v he

theorem D_commute (hf : SmoothAt f z) (v w : Plane) :
    D v (D w f) z = D w (D v f) z := by
  have hd := (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  unfold D
  rw [fderiv_clm_apply hd (differentiableAt_const w),
      fderiv_clm_apply hd (differentiableAt_const v)]
  simpa using hf.isSymmSndFDerivAt (by simp) v w

theorem D_add (v : Plane) (hf : SmoothAt f z) (hg : SmoothAt g z) :
    D v (f + g) z = D v f z + D v g z := by
  unfold D
  rw [fderiv_add (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp))]
  rfl

theorem D_mul (v : Plane) (hf : SmoothAt f z) (hg : SmoothAt g z) :
    D v (f * g) z = f z * D v g z + g z * D v f z := by
  unfold D
  rw [fderiv_mul (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp))]
  rfl

@[simp] theorem D_neg (v : Plane) (f : Scalar) : D v (-f) = -D v f := by
  funext p
  simp [D, fderiv_neg]

theorem IntegralOn.divergence (h : IntegralOn I B W U) (hz : z ∈ U) :
    D X I.u z + D Y I.v z = 0 := by
  have eq := h.equations hz
  have ha := eq.d
  have hb := eq.f
  simp only [coefficients] at ha hb
  linear_combination ha + hb

/-- If the electric force vanishes locally, the linear part is tangent
to level sets of the magnetic field. This follows by differentiating m. -/
theorem IntegralOn.tangent (h : IntegralOn I B W U) (ho : IsOpen U) (hz : z ∈ U)
    (hB : SmoothAt B z) (flat : ∀ᶠ w in 𝓝 z, D X W w = 0 ∧ D Y W w = 0) :
    I.u z * D X B z + I.v z * D Y B z = 0 := by
  have he : D X I.m =ᶠ[𝓝 z] -(B * I.v) := by
    filter_upwards [ho.mem_nhds hz, flat] with w hw hf
    have e := (h.equations hw).b
    simp only [coefficients, hf.1, hf.2, mul_zero, sub_zero] at e
    exact eq_neg_of_add_eq_zero_left e
  have hf : D Y I.m =ᶠ[𝓝 z] B * I.u := by
    filter_upwards [ho.mem_nhds hz, flat] with w hw hf
    have e := (h.equations hw).c
    simp only [coefficients, hf.1, hf.2, mul_zero, sub_zero] at e
    exact sub_eq_zero.mp e
  have r := h.regular z hz
  have hm := D_commute r.m X Y
  rw [D_congr X hf, D_congr Y he, D_neg, Pi.neg_apply, D_mul X hB r.u,
      D_mul Y hB r.v] at hm
  linear_combination hm - B z * h.divergence hz

/-- A necessary second-order PDE for B. The coefficients u, v and m of
lower degree, as well as the scalar potential, have been eliminated. -/
def compatibility (T S B : Scalar) (z : Plane) : ℝ :=
  D X (D X (T * B)) z - D Y (D Y (T * B)) z - D X (D Y (fun w => 2 * S w * B w)) z

theorem IntegralOn.compatible (h : IntegralOn I B W U) (ho : IsOpen U) (hz : z ∈ U) :
    compatibility I.T (I.A - I.C) B z = 0 := by
  have hxx : D X I.u =ᶠ[𝓝 z] -(I.T * B) := by
    filter_upwards [ho.mem_nhds hz] with w hw
    exact eq_neg_of_add_eq_zero_left (h.equations hw).d
  have hyy : D Y I.v =ᶠ[𝓝 z] I.T * B := by
    filter_upwards [ho.mem_nhds hz] with w hw
    exact sub_eq_zero.mp (h.equations hw).f
  have hxy : D Y I.u + D X I.v =ᶠ[𝓝 z] fun w => 2 * (I.A - I.C) w * B w := by
    filter_upwards [ho.mem_nhds hz] with w hw
    exact sub_eq_zero.mp (h.equations hw).e
  have r := h.regular z hz
  have hsum : D Y (D Y I.u + D X I.v) =ᶠ[𝓝 z] D Y (D Y I.u) + D Y (D X I.v) := by
    filter_upwards [ho.mem_nhds hz] with w hw
    have rw' := h.regular w hw
    exact D_add Y (smooth_D rw'.u Y) (smooth_D rw'.v X)
  have hswap : D Y (D X I.u) =ᶠ[𝓝 z] D X (D Y I.u) := by
    filter_upwards [ho.mem_nhds hz] with w hw
    exact D_commute (h.regular w hw).u Y X
  have hswap' : D Y (D X I.v) =ᶠ[𝓝 z] D X (D Y I.v) := by
    filter_upwards [ho.mem_nhds hz] with w hw
    exact D_commute (h.regular w hw).v Y X
  unfold compatibility
  rw [← D_congr X (D_eventually Y hxy), D_congr X hsum,
      D_add X (smooth_D (smooth_D r.u Y) Y) (smooth_D (smooth_D r.v X) Y),
      D_commute (smooth_D r.u Y) X Y, ← D_congr Y hswap, D_congr X hswap',
      D_congr Y (D_eventually Y hxx), D_congr X (D_eventually X hyy)]
  simp only [D_neg, Pi.neg_apply]
  ring

end PhysicsCAS.Magnetic
