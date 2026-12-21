module

public import PhysicsCAS.Magnetic.Compatibility

/-!
A local obstruction to two conserved quadratic polynomials.
The determinant below uses only the coefficients of the linear terms.
It is not the rank of the integrals on phase space.
-/

@[expose] public section
noncomputable section
namespace PhysicsCAS.Magnetic

open scoped ContDiff Topology
open Filter

variable {z : Plane} {f B W : Scalar} {U : Set Plane} {I J : Quadratic}

def detLinear (I J : Quadratic) (z : Plane) : ℝ :=
  I.u z * J.v z - I.v z * J.u z

theorem detLinear_continuousAt (hi : RegularAt I z) (hj : RegularAt J z) :
    ContinuousAt (detLinear I J) z :=
  (hi.u.continuousAt.mul hj.v.continuousAt).sub (hi.v.continuousAt.mul hj.u.continuousAt)

private theorem zero_gradient (hd : detLinear I J z ≠ 0)
    (hi : I.u z * D X f z + I.v z * D Y f z = 0)
    (hj : J.u z * D X f z + J.v z * D Y f z = 0) :
    D X f z = 0 ∧ D Y f z = 0 := by
  unfold detLinear at hd
  constructor
  · apply (mul_eq_zero.mp
      (show (I.u z * J.v z - I.v z * J.u z) * D X f z = 0 by
        linear_combination J.v z * hi - I.v z * hj)).resolve_left hd
  · apply (mul_eq_zero.mp
      (show (I.u z * J.v z - I.v z * J.u z) * D Y f z = 0 by
        linear_combination I.u z * hj - J.u z * hi)).resolve_left hd

theorem fderiv_zero_of_components (hx : D X f z = 0) (hy : D Y f z = 0) :
    fderiv ℝ f z = 0 := by
  apply ContinuousLinearMap.ext
  rintro ⟨p,q⟩
  change D (p,q) f z = 0
  rw [D_components, hx, hy]
  ring

/-- At every point with independent linear parts the scalar potential
and magnetic field both have zero derivative. -/
theorem regular_point (hi : IntegralOn I B W U) (hj : IntegralOn J B W U)
    (ho : IsOpen U) (hz : z ∈ U) (hB : SmoothAt B z) (hd : detLinear I J z ≠ 0) :
    fderiv ℝ W z = 0 ∧ fderiv ℝ B z = 0 := by
  have hc := detLinear_continuousAt (hi.regular z hz) (hj.regular z hz)
  have flat : ∀ᶠ w in 𝓝 z, D X W w = 0 ∧ D Y W w = 0 := by
    filter_upwards [ho.mem_nhds hz, hc.eventually_ne hd] with w hw hdet
    exact zero_gradient hdet (neg_eq_zero.mp (hi.equations hw).a)
      (neg_eq_zero.mp (hj.equations hw).a)
  have hb := zero_gradient hd (hi.tangent ho hz hB flat) (hj.tangent ho hz hB flat)
  exact ⟨fderiv_zero_of_components flat.self_of_nhds.1 flat.self_of_nhds.2,
    fderiv_zero_of_components hb.1 hb.2⟩

theorem necessary_dependence (hi : IntegralOn I B W U) (hj : IntegralOn J B W U)
    (ho : IsOpen U) (hz : z ∈ U) (hB : SmoothAt B z)
    (variation : fderiv ℝ W z ≠ 0 ∨ fderiv ℝ B z ≠ 0) : detLinear I J z = 0 := by
  by_contra hd
  obtain ⟨hw, hb⟩ := regular_point hi hj ho hz hB hd
  exact variation.elim (fun h => h hw) (fun h => h hb)

private theorem constant_of_dense_zero {S : Set Plane} (ho : IsOpen U)
    (hc : IsPreconnected U) (hf : ∀ w ∈ U, SmoothAt f w) (hd : U ⊆ closure S)
    (hs : ∀ w ∈ S, fderiv ℝ f w = 0) :
    ∀ z ∈ U, ∀ w ∈ U, f z = f w := by
  have hzero : Set.EqOn (fderiv ℝ f) 0 U := by
    intro w hw
    have hcont := ((hf w hw).fderiv_right (m := ∞) (by simp)).continuousAt
    have hmem := (hcont.continuousWithinAt (s := S)).mem_closure_image (hd hw)
    have hsub : fderiv ℝ f '' S ⊆ {0} := by
      rintro _ ⟨r, hr, rfl⟩
      exact hs r hr
    exact (closure_minimal hsub isClosed_singleton) hmem
  have hdiff : DifferentiableOn ℝ f U :=
    fun r hr => ((hf r hr).differentiableAt (by simp)).differentiableWithinAt
  exact fun _ hz _ hw => ho.is_const_of_fderiv_eq_zero hc hdiff hzero hz hw

/-- Conditional rigidity on an arbitrary connected open domain. The remaining
classification problem is to justify density or exclude each degenerate case. -/
theorem rigidity_of_dense (hi : IntegralOn I B W U) (hj : IntegralOn J B W U)
    (ho : IsOpen U) (hc : IsPreconnected U) (hB : ∀ z ∈ U, SmoothAt B z)
    (hW : ∀ z ∈ U, SmoothAt W z) (hd : U ⊆ closure {z | z ∈ U ∧ detLinear I J z ≠ 0}) :
    ∀ z ∈ U, ∀ w ∈ U, W z = W w ∧ B z = B w := by
  have hzero : ∀ z ∈ {z | z ∈ U ∧ detLinear I J z ≠ 0},
      fderiv ℝ W z = 0 ∧ fderiv ℝ B z = 0 :=
    fun z h => regular_point hi hj ho h.1 (hB z h.1) h.2
  have hw := constant_of_dense_zero ho hc hW hd (fun z h => (hzero z h).1)
  have hb := constant_of_dense_zero ho hc hB hd (fun z h => (hzero z h).2)
  exact fun z hz w hw' => ⟨hw z hz w hw', hb z hz w hw'⟩


/-- It suffices to exclude collinearity on open patches with nonzero field.
Nothing is assumed about the zero set. The derivative of B² vanishes there
automatically, so a single nonzero value suffices on the connected domain. -/
theorem rigidity_of_patch_obstruction (hi : IntegralOn I B W U) (hj : IntegralOn J B W U)
    (ho : IsOpen U) (hc : IsPreconnected U) (hB : ∀ z ∈ U, SmoothAt B z)
    (hW : ∀ z ∈ U, SmoothAt W z) (hn : ∃ w ∈ U, B w ≠ 0)
    (patch : ∀ V : Set Plane, IsOpen V → V.Nonempty → V ⊆ U →
      (∀ w ∈ V, B w ≠ 0) → ∃ w ∈ V, detLinear I J w ≠ 0) :
    ∀ z ∈ U, ∀ w ∈ U, W z = W w ∧ B z = B w := by
  let R : Set Plane := {z | z ∈ U ∧ detLinear I J z ≠ 0}
  have hd (w : Plane) (hw : w ∈ U) (hb : B w ≠ 0) : w ∈ closure R := by
    rw [mem_closure_iff]
    intro V hv hwv
    have he := (hB w hw).continuousAt.eventually_ne hb
    obtain ⟨T,ht,hto,hwt⟩ := mem_nhds_iff.mp he
    obtain ⟨v, ⟨⟨hvu,hvv⟩,hvt⟩, hdet⟩ := patch (U ∩ V ∩ T)
      ((ho.inter hv).inter hto) ⟨w, ⟨hw,hwv⟩,hwt⟩
      (fun _ h => h.1.1) (fun _ h => ht h.2)
    exact ⟨v,hvv,hvu,hdet⟩
  have df (w : Plane) (hw : w ∈ U) (hb : B w ≠ 0) : fderiv ℝ B w = 0 := by
    have hcont := ((hB w hw).fderiv_right (m := ∞) (by simp)).continuousAt
    have hmem := (hcont.continuousWithinAt (s := R)).mem_closure_image (hd w hw hb)
    have hsub : fderiv ℝ B '' R ⊆ {0} := by
      rintro _ ⟨z,⟨hz,hr⟩,rfl⟩
      exact (regular_point hi hj ho hz (hB z hz) hr).2
    exact (closure_minimal hsub isClosed_singleton) hmem
  have hs : ∀ z ∈ U, SmoothAt (B * B) z := fun z hz => (hB z hz).mul (hB z hz)
  have hsq : ∀ z ∈ U, fderiv ℝ (B * B) z = 0 := by
    intro z hz
    have hf := (hB z hz).differentiableAt (by simp)
    rw [fderiv_mul hf hf]
    by_cases hb : B z = 0
    · simp [hb]
    · simp [df z hz hb]
  have hconst := constant_of_dense_zero ho hc hs subset_closure hsq
  obtain ⟨v,hv,hbv⟩ := hn
  apply rigidity_of_dense hi hj ho hc hB hW
  intro z hz
  apply hd z hz
  intro hb
  have he := hconst z hz v hv
  simp [hb, hbv] at he

end PhysicsCAS.Magnetic
