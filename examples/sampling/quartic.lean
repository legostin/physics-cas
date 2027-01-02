import PhysicsCAS.Sampling

noncomputable section
namespace Generated
open PolynomialProbe.Robust.Relative Real
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

private theorem boundary : (3/10 : ℝ) < threshold 4 := by
  rewrite [threshold_eq,show 1/(2*(4:ℕ):ℝ)=(1/8 : ℝ) by norm_num]
  apply sinAbove (r:=(1/8 : ℝ)) (x:=(49/125 : ℝ)) 0
  all_goals norm_num [sinePart,Finset.sum_range_succ]

private theorem previous : sin (π*gridAngle 4 0) ≤ (3/10 : ℝ) := by
  rewrite [show gridAngle 4 0=(0 : ℝ) by norm_num [gridAngle]]
  norm_num

private theorem selected : (3/10 : ℝ) < sin (π*gridAngle 4 1) := by
  rewrite [show gridAngle 4 1=(1/10 : ℝ) by norm_num [gridAngle]]
  apply sinAbove (r:=(1/10 : ℝ)) (x:=(157/500 : ℝ)) 0
  all_goals norm_num [sinePart,Finset.sum_range_succ]

theorem constraints : Bounds 4 ((3/10 : ℝ)) 15 15 5 :=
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
