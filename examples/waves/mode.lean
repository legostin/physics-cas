-- Generated for the final ODE in normalized coordinates.
-- This theorem does not certify the metric, parameter fit or independence.
import PhysicsCAS.Lab
open PhysicsCAS PhysicsCAS.Signal PhysicsCAS.Lab
namespace Generated
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
variable {I : Set ℝ}

theorem conservation
    (ho : IsOpen I)
    (hc : IsPreconnected I)
    (q_x0 q_x1 q_v0 q_v1 : Curve I)
    (h_x0 : ∀ u ∈ I, q_x0.rate u = (q_v0.value u))
    (h_x1 : ∀ u ∈ I, q_x1.rate u = (q_v1.value u))
    (h_v0 : ∀ u ∈ I, q_v0.rate u = (((-95/32 : ℝ) * (q_x0.value u)) + ((-1/2 : ℝ) * (q_x1.value u))))
    (h_v1 : ∀ u ∈ I, q_v1.rate u = ((-1/256 : ℝ) * (((95 : ℝ) * (q_x0.value u)) + ((784 : ℝ) * (q_x1.value u)))))
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    (plus (plus (plus (plus (product (constant (-96)) (raised q_v0 2)) (product (constant (-95)) (raised q_x0 2))) (product (constant (256)) (raised q_x1 2))) (product (product (constant (1024)) q_v0) q_v1)) (product (product (constant (3040)) q_x0) q_x1)).value s = (plus (plus (plus (plus (product (constant (-96)) (raised q_v0 2)) (product (constant (-95)) (raised q_x0 2))) (product (constant (256)) (raised q_x1 2))) (product (product (constant (1024)) q_v0) q_v1)) (product (product (constant (3040)) q_x0) q_x1)).value t ∧
    (plus (plus (plus (plus (product (constant (3040)) (raised q_v0 2)) (product (constant (4096)) (raised q_v1 2))) (product (constant (9025)) (raised q_x0 2))) (product (constant (12544)) (raised q_x1 2))) (product (product (constant (3040)) q_x0) q_x1)).value s = (plus (plus (plus (plus (product (constant (3040)) (raised q_v0 2)) (product (constant (4096)) (raised q_v1 2))) (product (constant (9025)) (raised q_x0 2))) (product (constant (12544)) (raised q_x1 2))) (product (product (constant (3040)) q_x0) q_x1)).value t := by
  have c1 : (plus (plus (plus (plus (product (constant (-96)) (raised q_v0 2)) (product (constant (-95)) (raised q_x0 2))) (product (constant (256)) (raised q_x1 2))) (product (product (constant (1024)) q_v0) q_v1)) (product (product (constant (3040)) q_x0) q_x1)).value s = (plus (plus (plus (plus (product (constant (-96)) (raised q_v0 2)) (product (constant (-95)) (raised q_x0 2))) (product (constant (256)) (raised q_x1 2))) (product (product (constant (1024)) q_v0) q_v1)) (product (product (constant (3040)) q_x0) q_x1)).value t := by
    apply Signal.conserved (plus (plus (plus (plus (product (constant (-96)) (raised q_v0 2)) (product (constant (-95)) (raised q_x0 2))) (product (constant (256)) (raised q_x1 2))) (product (product (constant (1024)) q_v0) q_v1)) (product (product (constant (3040)) q_x0) q_x1)) ho hc _ hs ht
    intro u hu
    lab_discharge simp only [plus, product, raised, constant, param, reciprocal, Nat.reduceSub, Nat.cast_ofNat, h_x0 u hu, h_x1 u hu, h_v0 u hu, h_v1 u hu]
  have c2 : (plus (plus (plus (plus (product (constant (3040)) (raised q_v0 2)) (product (constant (4096)) (raised q_v1 2))) (product (constant (9025)) (raised q_x0 2))) (product (constant (12544)) (raised q_x1 2))) (product (product (constant (3040)) q_x0) q_x1)).value s = (plus (plus (plus (plus (product (constant (3040)) (raised q_v0 2)) (product (constant (4096)) (raised q_v1 2))) (product (constant (9025)) (raised q_x0 2))) (product (constant (12544)) (raised q_x1 2))) (product (product (constant (3040)) q_x0) q_x1)).value t := by
    apply Signal.conserved (plus (plus (plus (plus (product (constant (3040)) (raised q_v0 2)) (product (constant (4096)) (raised q_v1 2))) (product (constant (9025)) (raised q_x0 2))) (product (constant (12544)) (raised q_x1 2))) (product (product (constant (3040)) q_x0) q_x1)) ho hc _ hs ht
    intro u hu
    lab_discharge simp only [plus, product, raised, constant, param, reciprocal, Nat.reduceSub, Nat.cast_ofNat, h_x0 u hu, h_x1 u hu, h_v0 u hu, h_v1 u hu]
  exact ⟨c1, c2⟩

end Generated

#print axioms Generated.conservation
