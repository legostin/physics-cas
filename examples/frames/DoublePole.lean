-- Local obstruction in a translated coordinate X at any complex double pole.
-- Write J = A/(X^2 B), R = P/(X^k Q). The hypothesis is the cleared
-- identity 2 J R' + J' R = 2 J after canceling common factors.
import PhysicsCAS.Frames

open Polynomial
namespace Frames

theorem doublePole {K : Type*} [Field K] [CharZero K]
    (A B P Q : K[X]) (k : ℕ)
    (ha : A.eval 0 ≠ 0) (hb : B.eval 0 ≠ 0) (hq : Q.eval 0 ≠ 0)
    (reduced : P.eval 0 = 0 → k = 0)
    (h : X * (C 2 * A * B * (derivative P * Q - P * derivative Q)
            + (derivative A * B - A * derivative B) * P * Q)
        - C (2 * ((k : K) + 1)) * A * B * Q * P =
        X^(k+1) * (C 2 * A * B * Q^2)) : False := by
  have z := congrArg (eval (0 : K)) h
  have hn : (k : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have hp : P.eval 0 = 0 := by
    simpa [pow_succ, ha, hb, hq, hn] using z
  have hk := reduced hp
  subst k
  have e := congrArg (fun f : K[X] => eval 0 (derivative f)) h
  simp [derivative_mul, hp] at e
  have nz : (2 : K) * A.eval 0 * B.eval 0 * (Q.eval 0)^2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ha) hb) (pow_ne_zero _ hq)
  apply nz
  linear_combination -e

end Frames
#print axioms Frames.doublePole
