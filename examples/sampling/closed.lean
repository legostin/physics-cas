import PhysicsCAS.Sampling

noncomputable section
namespace Generated
open PolynomialProbe.Robust.Relative Real
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

private theorem boundary : (1/2 : ℝ) < threshold 2 := by
  rewrite [threshold_eq,show 1/(2*(2:ℕ):ℝ)=(1/4 : ℝ) by norm_num]
  apply sinAbove (r:=(1/4 : ℝ)) (x:=(157/200 : ℝ)) 0
  all_goals norm_num [sinePart,Finset.sum_range_succ]

private theorem previous : sin (π*gridAngle 2 1) ≤ (1/2 : ℝ) := by
  rewrite [show gridAngle 2 1=(1/6 : ℝ) by norm_num [gridAngle]]
  rewrite [sixth]
  norm_num

private theorem selected : (1/2 : ℝ) < sin (π*gridAngle 2 2) := by
  rewrite [show gridAngle 2 2=(1/5 : ℝ) by norm_num [gridAngle]]
  apply sinAbove (r:=(1/5 : ℝ)) (x:=(157/250 : ℝ)) 0
  all_goals norm_num [sinePart,Finset.sum_range_succ]

theorem constraints : Bounds 2 ((1/2 : ℝ)) 6 8 5 :=
  budget (by decide) (by norm_num) boundary 1 previous selected (by decide) (by decide) (by decide)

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
