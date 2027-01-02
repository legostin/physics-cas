import PhysicsCAS.CrossLab

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Generated
open Cross

def readings : List Band :=
  [⟨.plus, false, (0), (1), (1)⟩,
   ⟨.plus, true, (0), (0), (0)⟩,
   ⟨.minus, false, (0), (4), (4)⟩,
   ⟨.minus, true, (0), (0), (0)⟩,
   ⟨.xz, false, (0), (0), (0)⟩,
   ⟨.xz, true, (0), (0), (0)⟩,
   ⟨.yz, false, (0), (0), (0)⟩,
   ⟨.yz, true, (0), (0), (0)⟩,
   ⟨.zz, false, (0), (-8/3), (-8/3)⟩,
   ⟨.zz, true, (0), (0), (0)⟩,
   ⟨.plus, false, (1), (0), (0)⟩,
   ⟨.plus, true, (1), (0), (0)⟩,
   ⟨.minus, false, (0), (4), (4)⟩,
   ⟨.minus, true, (0), (0), (0)⟩,
   ⟨.xz, false, (0), (0), (0)⟩,
   ⟨.xz, true, (0), (0), (0)⟩,
   ⟨.yz, false, (0), (0), (0)⟩,
   ⟨.yz, true, (0), (0), (0)⟩,
   ⟨.zz, false, (0), (-8/3), (-8/3)⟩,
   ⟨.zz, true, (0), (0), (0)⟩,
   ⟨.plus, false, (0), (1), (1)⟩,
   ⟨.plus, true, (0), (0), (0)⟩,
   ⟨.minus, false, (1), (5), (5)⟩,
   ⟨.minus, true, (1), (0), (0)⟩,
   ⟨.xz, false, (0), (0), (0)⟩,
   ⟨.xz, true, (0), (0), (0)⟩,
   ⟨.yz, false, (0), (0), (0)⟩,
   ⟨.yz, true, (0), (0), (0)⟩,
   ⟨.zz, false, (0), (-8/3), (-8/3)⟩,
   ⟨.zz, true, (0), (0), (0)⟩]

theorem constraints : Report readings (0) (1/2) (1/2) (8/3) := by
  apply Cross.summary <;> decide +kernel

end Generated

#print axioms Generated.constraints
#print axioms Cross.classification
#print axioms Cross.dictionary
#print axioms Cross.test
#print axioms Cross.blind
#print axioms Cross.sampling
