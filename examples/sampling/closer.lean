import PhysicsCAS.Sampling

noncomputable section
namespace Generated
open PolynomialProbe.Robust.Relative Real
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000

private theorem boundary : (191/500 : ℝ) < threshold 4 := by
  rewrite [threshold_eq,show 1/(2*(4:ℕ):ℝ)=(1/8 : ℝ) by norm_num]
  apply sinAbove (r:=(1/8 : ℝ)) (x:=(392699/1000000 : ℝ)) 1
  all_goals norm_num [sinePart,Finset.sum_range_succ]

private theorem previous : sin (π*gridAngle 4 132) ≤ (191/500 : ℝ) := by
  rewrite [show gridAngle 4 132=(66/529 : ℝ) by norm_num [gridAngle]]
  apply sinBelow (r:=(66/529 : ℝ)) (x:=(391957/1000000 : ℝ)) 1
  all_goals norm_num [sinePart,Finset.sum_range_succ]

private theorem selected : (191/500 : ℝ) < sin (π*gridAngle 4 133) := by
  rewrite [show gridAngle 4 133=(133/1066 : ℝ) by norm_num [gridAngle]]
  apply sinAbove (r:=(133/1066 : ℝ)) (x:=(195981/500000 : ℝ)) 1
  all_goals norm_num [sinePart,Finset.sum_range_succ]

theorem constraints : Bounds 4 ((191/500 : ℝ)) 533 543 533 ∧ 543 ≤ 543 :=
  ⟨budget (by decide) (by norm_num) boundary 132 previous selected (by decide) (by decide) (by decide), by decide⟩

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
