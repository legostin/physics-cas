import PhysicsCAS.CrossLab

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
namespace Generated
open Cross

def uSet : Finset ℚ := {(0), (1)}
def uOrder (t : ℚ) : ℕ := if t=(0) then 1 else 0
def vSet : Finset ℚ := {(0), (1/2), (1)}
def vOrder (t : ℚ) : ℕ := if t=(0) then 1 else if t=(1) then 1 else 0

theorem constraints {E : Type} [Field E] [CharZero E]
    (F : Frame E) (i : E) (f : Fixed F i) (j : i^2= -1)
    (r : HasRoots E) (u v : E) (x : RightMoving F u) (y : LeftMoving F v)
    (p : F.u u ≠ 0) (q : F.v v ≠ 0)
    (ι : ℚ →+* E) (l : ∀ z, Fixed F (ι z)) :
    Decides F ι u v uSet vSet uOrder vOrder 1 4 := by
  rw [sampling F i f j r u v x y p q ι l uSet vSet uOrder vOrder 1 4
    (by decide +kernel) (by decide +kernel) (by decide) (by decide)]
  decide +kernel

end Generated

#print axioms Generated.constraints
#print axioms Cross.classification
#print axioms Cross.dictionary
#print axioms Cross.test
#print axioms Cross.blind
#print axioms Cross.sampling
