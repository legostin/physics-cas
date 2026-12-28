-- Kernel checks the compiled trees and amplitude cuts.
-- Row coefficients, observation windows and physical input are external.
import PhysicsCAS.Phase

namespace Generated
set_option maxHeartbeats 2500000
set_option linter.unusedVariables false

set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

def claim0 : Prop :=
  (-21:ℚ) < (1:ℚ) ∧
  0 ≤ (0:ℚ)

private theorem check0 : claim0 := by
  unfold claim0
  decide +kernel

def claim1 : Prop :=
  0 < (4999/5000:ℚ) ∧
  (-21:ℚ)*(4999/5000:ℚ) ≤ (-21:ℚ)*(4999/5000:ℚ) ∧
  (-21:ℚ)*(5001/5000:ℚ) ≤ (-21:ℚ)*(4999/5000:ℚ) ∧
  0 < (14979/5000:ℚ) ∧
  (14979/5000:ℚ) ≤ (3:ℚ)-(1:ℚ)-(0:ℚ)-2*(10:ℚ)-(-21:ℚ)*(4999/5000:ℚ)

private theorem check1 : claim1 := by
  unfold claim1
  decide +kernel

def claim2 : Prop :=
  PhaseLaw.Tree.ok 10 (.phase (.phase (.phase (.phase (.done (.one (9762065403) (763613381)))
   (.phase (.done (.one (9762065403) (953802147)))
   (.phase (.done (.one (9762065403) (626751428)))
   (.done (.one (9762065403) (707111064))))))
   (.phase (.phase (.phase (.done (.one (9762065403) (780660832)))
   (.done (.one (9762065403) (846692410))))
   (.phase (.done (.one (9762065403) (904569876)))
   (.done (.one (9762065403) (953735842)))))
   (.phase (.phase (.phase (.done (.one (9762065403) (527568305)))
   (.done (.one (9762065403) (537011817))))
   (.phase (.done (.one (9762065403) (545161619)))
   (.done (.one (9762065403) (551998080)))))
   (.phase (.phase (.done (.one (9762065403) (557504728)))
   (.done (.one (9762065403) (561668299))))
   (.phase (.done (.one (9762065403) (564478762)))
   (.done (.one (9762065403) (565929347))))))))
   (.phase (.phase (.phase (.phase (.phase (.done (.one (9762065403) (566016558)))
   (.done (.one (9762065403) (564740184))))
   (.phase (.done (.one (9762065403) (562103303)))
   (.done (.one (9762065403) (558112265)))))
   (.phase (.phase (.done (.one (9762065403) (552776686)))
   (.done (.one (9762065403) (546109421))))
   (.phase (.done (.one (9762065403) (538126529)))
   (.done (.one (9762065403) (528847243))))))
   (.phase (.phase (.done (.one (9762065403) (956571470)))
   (.done (.one (9762065403) (907979505))))
   (.phase (.done (.one (9762065403) (850643202)))
   (.done (.one (9762065403) (785114740))))))
   (.phase (.phase (.phase (.done (.one (9762065403) (712025194)))
   (.done (.one (9762065403) (632078456))))
   (.done (.one (9762065403) (965069095))))
   (.done (.one (9762065403) (787852334))))))
   (.phase (.phase (.phase (.done (.one (9762065403) (787901225)))
   (.phase (.done (.one (9762065403) (965139631)))
   (.phase (.done (.one (9762065403) (632158846)))
   (.done (.one (9762065403) (712114664))))))
   (.phase (.phase (.phase (.done (.one (9762065403) (785212429)))
   (.done (.one (9762065403) (850748168))))
   (.phase (.done (.one (9762065403) (908090738)))
   (.done (.one (9762065403) (956687897)))))
   (.phase (.phase (.phase (.done (.one (9762065403) (528965851)))
   (.done (.one (9762065403) (538247032))))
   (.phase (.done (.one (9762065403) (546231527)))
   (.done (.one (9762065403) (552900102)))))
   (.phase (.phase (.done (.one (9762065403) (558236693)))
   (.done (.one (9762065403) (562228444))))
   (.phase (.done (.one (9762065403) (564865737)))
   (.done (.one (9762065403) (566142218))))))))
   (.phase (.phase (.phase (.phase (.phase (.done (.one (9762065403) (566054813)))
   (.done (.one (9762065403) (564603733))))
   (.phase (.done (.one (9762065403) (561792472)))
   (.done (.one (9762065403) (557627805)))))
   (.phase (.phase (.done (.one (9762065403) (552119764)))
   (.done (.one (9762065403) (545281617))))
   (.phase (.done (.one (9762065403) (537129839)))
   (.done (.one (9762065403) (527684068))))))
   (.phase (.phase (.done (.one (9762065403) (953846256)))
   (.done (.one (9762065403) (904673877))))
   (.phase (.done (.one (9762065403) (846788996)))
   (.done (.one (9762065403) (780749073))))))
   (.phase (.phase (.phase (.done (.one (9762065403) (707190110)))
   (.done (.one (9762065403) (626820519))))
   (.done (.one (9762065403) (953849433))))
   (.done (.one (9762065403) (763613381))))))) = true

private theorem check2 : claim2 := by
  unfold claim2
  decide +kernel

theorem constraints : (claim0 ∧ (claim1 ∧ claim2)) :=
  ⟨check0, ⟨check1, check2⟩⟩

end Generated
#print axioms Generated.constraints
#print axioms ExposureLaw.chord
#print axioms ExposureLaw.taylor
#print axioms VirialLaw.clockHessian
#print axioms DriftLaw.curvature
#print axioms DriftLaw.energyScale
#print axioms DriftLaw.cubicScale
#print axioms PendulumLaw.balanced
#print axioms DriftLaw.recenter
#print axioms PhaseLaw.tube
#print axioms PhaseLaw.tune
#print axioms PhaseLaw.mix
#print axioms PhaseLaw.project
#print axioms PhaseLaw.readout
#print axioms PhaseLaw.signs
#print axioms PhaseLaw.caps
#print axioms PhaseLaw.single
#print axioms PhaseLaw.conflict
#print axioms PhaseLaw.Cut.reject
#print axioms PhaseLaw.cover
