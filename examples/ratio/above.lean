-- Upper witnesses and sharpness apply only to the strict polynomial tests.
import PhysicsCAS.Ratio

noncomputable section
namespace Generated
set_option maxHeartbeats 13000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false

theorem upper : ¬ Ratio.Holds (105 : ℝ) := by
  intro hm
  have hf : PlaneLimit.cubic (3 : ℝ) (0 : ℝ) (1 : ℝ) (5/57 : ℝ) < 0 := by norm_num [PlaneLimit.cubic]
  have hg : Ratio.secondCost (3 : ℝ) (0 : ℝ) (1 : ℝ) (5/57 : ℝ) < 0 := by norm_num [Ratio.secondCost,PlaneLimit.cubic]
  have bad := hm (3 : ℝ) (0 : ℝ) (1 : ℝ) (5/57 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hf hg
  norm_num at bad

theorem constraints :
    (¬ Ratio.Holds (105 : ℝ)) :=
  upper

end Generated

#print axioms Generated.constraints
#print axioms PlaneContraction.square
#print axioms PlaneContraction.derivs
#print axioms PlaneContraction.volEq
#print axioms PlaneContraction.blockEq
#print axioms PlaneContraction.periods
#print axioms PlaneContraction.compareBlock
#print axioms PlaneContraction.sumBound
#print axioms PlaneContraction.commute
#print axioms PlaneContraction.energy
#print axioms PlaneContraction.shiftEnergy
#print axioms PlaneContraction.majorant
#print axioms PlaneContraction.zero
#print axioms PlaneContraction.derivative
#print axioms PlaneContraction.tangent
#print axioms PlaneContraction.complete
#print axioms PlaneContraction.discriminant
#print axioms PlaneContraction.matrix
#print axioms PlaneContraction.identity
#print axioms PlaneContraction.restriction
#print axioms PlaneContraction.sum_eq
#print axioms PlaneContraction.small
#print axioms PlaneContraction.coupled
#print axioms PlaneContraction.variation
#print axioms PlaneContraction.compare
#print axioms PlaneContraction.stress
#print axioms PlaneContraction.secondBound
#print axioms PlaneContraction.strict
#print axioms PlaneContraction.paired
#print axioms PlaneContraction.sliceState
#print axioms PlaneLimit.condition
#print axioms PlaneLimit.result
#print axioms PlaneLimit.restricted
#print axioms PlaneLimit.fromSlice
#print axioms PlaneLimit.fromSign
#print axioms Ratio.lower
#print axioms Ratio.both
#print axioms Ratio.reduced
#print axioms Ratio.fromSlice
#print axioms Ratio.fromSign
#print axioms Ratio.monotone
#print axioms Ratio.pathOutside
