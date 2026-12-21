module

public import PhysicsCAS
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

@[expose] public section
noncomputable section
namespace PhysicsCAS.Frames
open Polynomial

-- If H = P/Q and L = (H'/H)^2, a relation (a H^n + b)L = c H^n + d
-- yields this polynomial identity. We only need divisibility on its right.
private theorem coefficient (P Q : ℝ[X]) (h : IsCoprime P Q) (n : ℕ)
    (a b : ℝ) (hb : b ≠ 0) :
    IsCoprime P (C a * P^(n+1) + C b * Q^(n+1)) := by
  have unit : IsCoprime P (C b) := by
    refine ⟨0, C b⁻¹, ?_⟩
    rw [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ hb, map_one]
  have cp : IsCoprime P (C b * Q^(n+1)) := unit.mul_right h.pow_right
  rw [add_comm, pow_succ P, ← mul_assoc]
  exact cp.add_mul_right_right _

theorem constantRatio (P Q : ℝ[X]) (h : IsCoprime P Q) (n : ℕ)
    (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (S : ℝ[X])
    (e : (C a * P^(n+1) + C b * Q^(n+1)) * (derivative P * Q - P * derivative Q)^2 =
      S * (P * Q)^2) :
    P = C (P.coeff 0) ∧ Q = C (Q.coeff 0) := by
  have p := coefficient P Q h n a b hb
  have q := coefficient Q P h.symm n b a ha
  rw [add_comm] at q
  have both := p.mul_left q
  have dvd : (P * Q)^2 ∣ (derivative P * Q - P * derivative Q)^2 :=
    both.pow_left.dvd_of_dvd_mul_left (by rw [e]; exact dvd_mul_left _ _)
  have key := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero).mp dvd
  have pdiv := (dvd_mul_right P Q).trans key
  have qdiv := (dvd_mul_left Q P).trans key
  have dp := (dvd_sub_left (dvd_mul_right P (derivative Q))).mp pdiv
  have dq := (dvd_sub_right (dvd_mul_left Q (derivative P))).mp qdiv
  exact ⟨eq_C_of_derivative_eq_zero (dvd_derivative_iff.mp (h.dvd_of_dvd_mul_right dp)),
    eq_C_of_derivative_eq_zero (dvd_derivative_iff.mp (h.symm.dvd_of_dvd_mul_left dq))⟩

-- A polynomial combination reducing to a nonzero univariate germ excludes
-- any simultaneous solution on a sufficiently small punctured neighborhood.
theorem isolated (A B : ℝ → ℝ → ℝ) (p : ℝ → ℝ) (k : ℕ)
    (hp : Continuous p) (hn : p 0 ≠ 0)
    (h : ∀ x t, A x t = 0 → B x t = 0 → x^k * p x = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x t : ℝ, |x| < δ → x ≠ 0 → A x t = 0 → B x t ≠ 0 := by
  obtain ⟨δ, hd, he⟩ := Metric.eventually_nhds_iff.mp (hp.continuousAt.eventually_ne hn)
  refine ⟨δ, hd, ?_⟩
  intro x t hx hnz hA hB
  exact mul_ne_zero (pow_ne_zero k hnz) (he (by simpa [Real.dist_eq] using hx)) (h x t hA hB)

end PhysicsCAS.Frames
