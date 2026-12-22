-- Generated for the final ODE in normalized coordinates.
-- This theorem does not certify the metric, parameter fit or independence.
import PhysicsCAS.Lab
open PhysicsCAS PhysicsCAS.Signal PhysicsCAS.Lab
namespace Generated
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
variable {I : Set ℝ}

theorem conservation
    (p_M p_Q p_b : ℝ)
    (ho : IsOpen I)
    (hc : IsPreconnected I)
    (q_u q_w : Curve I)
    (h_u : ∀ u ∈ I, q_u.rate u = (q_w.value u))
    (h_w : ∀ u ∈ I, q_w.rate u = ((((((-1 : ℝ) * (q_u.value u)) + (p_M * p_b)) + (((-2 : ℝ) * (p_Q ^ 2)) * ((q_u.value u) ^ 3))) + (((3 : ℝ) * p_M) * ((q_u.value u) ^ 2))) + ((((-1 : ℝ) * p_b) * (q_u.value u)) * (p_Q ^ 2))))
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    (plus (plus (plus (plus (raised q_w 2) (product (raised (constant p_Q) 2) (raised q_u 4))) (product (raised q_u 2) (plus (constant (1)) (product (constant p_b) (raised (constant p_Q) 2))))) (product (product (constant (-2)) (constant p_M)) (raised q_u 3))) (product (product (product (constant (-2)) (constant p_M)) (constant p_b)) q_u)).value s = (plus (plus (plus (plus (raised q_w 2) (product (raised (constant p_Q) 2) (raised q_u 4))) (product (raised q_u 2) (plus (constant (1)) (product (constant p_b) (raised (constant p_Q) 2))))) (product (product (constant (-2)) (constant p_M)) (raised q_u 3))) (product (product (product (constant (-2)) (constant p_M)) (constant p_b)) q_u)).value t := by
  have c1 : (plus (plus (plus (plus (raised q_w 2) (product (raised (constant p_Q) 2) (raised q_u 4))) (product (raised q_u 2) (plus (constant (1)) (product (constant p_b) (raised (constant p_Q) 2))))) (product (product (constant (-2)) (constant p_M)) (raised q_u 3))) (product (product (product (constant (-2)) (constant p_M)) (constant p_b)) q_u)).value s = (plus (plus (plus (plus (raised q_w 2) (product (raised (constant p_Q) 2) (raised q_u 4))) (product (raised q_u 2) (plus (constant (1)) (product (constant p_b) (raised (constant p_Q) 2))))) (product (product (constant (-2)) (constant p_M)) (raised q_u 3))) (product (product (product (constant (-2)) (constant p_M)) (constant p_b)) q_u)).value t := by
    apply Signal.conserved (plus (plus (plus (plus (raised q_w 2) (product (raised (constant p_Q) 2) (raised q_u 4))) (product (raised q_u 2) (plus (constant (1)) (product (constant p_b) (raised (constant p_Q) 2))))) (product (product (constant (-2)) (constant p_M)) (raised q_u 3))) (product (product (product (constant (-2)) (constant p_M)) (constant p_b)) q_u)) ho hc _ hs ht
    intro u hu
    lab_discharge simp only [plus, product, raised, constant, param, reciprocal, Nat.reduceSub, Nat.cast_ofNat, h_u u hu, h_w u hu]
  exact c1

end Generated

#print axioms Generated.conservation
