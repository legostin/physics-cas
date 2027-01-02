module

public import CurvatureBridge
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Proof

/-! Apply the upstream visibility and curvature theorems to the sampling test. -/
set_option autoImplicit false
namespace PhysicsCAS.December
open OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching

public theorem universalSampling : CurvatureSampling :=
  @viaVisibility programmableVisibility kAPI

end PhysicsCAS.December
