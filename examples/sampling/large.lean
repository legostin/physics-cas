import PhysicsCAS.Sampling

noncomputable section
namespace Generated
open PolynomialProbe.Robust.Relative Real
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

private theorem boundary : (9567/25000 : ℝ) < threshold 4 := by
  rewrite [threshold_eq,show 1/(2*(4:ℕ):ℝ)=(1/8 : ℝ) by norm_num]
  apply sinAbove (r:=(1/8 : ℝ)) (x:=(392699/1000000 : ℝ)) 1
  all_goals norm_num [sinePart,Finset.sum_range_succ]

private theorem previous : sin (π*gridAngle 4 26425) ≤ (9567/25000 : ℝ) := by
  rewrite [show gridAngle 4 26425=(26425/211402 : ℝ) by norm_num [gridAngle]]
  apply sinBelow (r:=(26425/211402 : ℝ)) (x:=(392695366511/1000000000000 : ℝ)) 3
  all_goals norm_num [sinePart,Finset.sum_range_succ]

private theorem selected : (9567/25000 : ℝ) < sin (π*gridAngle 4 26426) := by
  rewrite [show gridAngle 4 26426=(13213/105705 : ℝ) by norm_num [gridAngle]]
  apply sinAbove (r:=(13213/105705 : ℝ)) (x:=(392695366651/1000000000000 : ℝ)) 3
  all_goals norm_num [sinePart,Finset.sum_range_succ]

theorem constraints : Bounds 4 ((9567/25000 : ℝ)) 105705 105715 105705 :=
  budget (by decide) (by norm_num) boundary 26425 previous selected (by decide) (by decide) (by decide)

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
