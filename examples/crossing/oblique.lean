import PhysicsCAS.CrossLab

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Generated
open Cross

def readings : List Band :=
  [⟨.plus, false, (2/7), (1), (1)⟩,
   ⟨.plus, true, (2/7), (-3), (-2)⟩,
   ⟨.minus, false, (-1), (-1), (0)⟩,
   ⟨.plus, false, (7), (1), (1)⟩,
   ⟨.plus, true, (7), (1), (2)⟩,
   ⟨.minus, false, (0), (3), (5)⟩,
   ⟨.yz, false, (0), (2), (2)⟩,
   ⟨.yz, true, (0), (-3), (-3)⟩]

theorem constraints : Report readings (0) (3/2) (3/2) (3) := by
  apply Cross.summary <;> decide +kernel

end Generated

#print axioms Generated.constraints
#print axioms Cross.classification
#print axioms Cross.dictionary
#print axioms Cross.test
#print axioms Cross.blind
#print axioms Cross.sampling
