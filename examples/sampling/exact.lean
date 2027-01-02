import PhysicsCAS.Sampling

noncomputable section
namespace Generated
open PolynomialProbe.Robust.Relative Real
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

private theorem boundary : (0 : ℝ) < threshold 8 := by
  rewrite [threshold_eq,show 1/(2*(8:ℕ):ℝ)=(1/16 : ℝ) by norm_num]
  exact positive (by norm_num) (by norm_num)

private theorem previous : sin (π*gridAngle 8 0) ≤ (0 : ℝ) := by
  rewrite [show gridAngle 8 0=(0 : ℝ) by norm_num [gridAngle]]
  norm_num

private theorem selected : (0 : ℝ) < sin (π*gridAngle 8 1) := by
  rewrite [show gridAngle 8 1=(1/18 : ℝ) by norm_num [gridAngle]]
  exact positive (by norm_num) (by norm_num)

theorem constraints : Bounds 8 ((0 : ℝ)) 45 45 9 :=
  budget (by decide) (by norm_num) boundary 0 previous selected (by decide) (by decide) (by decide)

end Generated

#print axioms Generated.constraints
#print axioms PolynomialProbe.Robust.Relative.sharp
#print axioms PolynomialProbe.Robust.Relative.minimum
#print axioms PolynomialProbe.Robust.Relative.maximum
#print axioms PolynomialProbe.Robust.Relative.optimal
#print axioms PolynomialProbe.Robust.Relative.exactForm
#print axioms PolynomialProbe.Robust.Relative.budget
#print axioms PolynomialProbe.Robust.Relative.failure
#print axioms PolynomialProbe.Robust.Relative.formula
#print axioms PolynomialProbe.Robust.Relative.active
#print axioms PolynomialProbe.Robust.Relative.sinAbove
#print axioms PolynomialProbe.Robust.Relative.sinBelow
#print axioms PolynomialProbe.Robust.stableSampling
#print axioms PolynomialProbe.Robust.fewer
#print axioms PolynomialProbe.Robust.Arc.obstruction
#print axioms PolynomialProbe.Robust.mesh_shield
