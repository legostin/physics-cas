import PhysicsCAS.Sampling

noncomputable section
namespace Generated
open PolynomialProbe.Robust.Relative Real
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

private theorem boundary : threshold 4 ≤ (39/100 : ℝ) := by
  rewrite [threshold_eq,show 1/(2*(4:ℕ):ℝ)=(1/8 : ℝ) by norm_num]
  apply sinBelow (r:=(1/8 : ℝ)) (x:=(3927/10000 : ℝ)) 1
  all_goals norm_num [sinePart,Finset.sum_range_succ]

theorem constraints : Aliases 4 ((39/100 : ℝ)) :=
  failure (by decide) boundary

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
