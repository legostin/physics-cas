module

public import PhysicsCAS.Phase
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Bounds for a positive sum of spin-two poles in a finite energy bin. -/
@[expose] public section
noncomputable section
namespace PoleLaw
open Real Finset
set_option maxHeartbeats 1800000

/-- A frozen log-radius in the permitted range. -/
theorem radius {r d : ℝ} (h : |r| ≤ d) (hd : d < 1) :
    1 - d ≤ exp (-r) ∧ exp (-r) ≤ 1 / (1 - d) := by
  obtain ⟨a,b⟩ := abs_le.mp h
  constructor
  · linarith [add_one_le_exp (-r)]
  · rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [add_one_le_exp r])

theorem shell {l u q m a b : ℝ} (hl : 0 < l) (hu : 0 < u)
    (hm : l*q ≤ m) (hM : m ≤ u*q)
    (lo : a/l < q) (hi : q < b/u) : a < m ∧ m < b := by
  rw [div_lt_iff₀ hl] at lo
  rw [lt_div_iff₀ hu] at hi
  constructor <;> nlinarith

/-- Transverse-traceless vertex after stripping the helicity tensor. -/
theorem vertex {e k m : ℝ} (h : e^2 = k^2 + m^2) :
    e^2 + k^2 + m^2 = (2*e)^2/2 := by linarith

theorem velocity {a b r v : ℝ} (hr : 0 ≤ r) (ha : r ≤ a)
    (hv : 0 ≤ v) (hs : v^2 = 1-4*r^2) (hb : b^2 ≤ 1-4*a^2) : b ≤ v := by
  nlinarith

/-- The same unit vector can be used for every mass in a bin. -/
theorem coherent {n : ℕ} {u v : Fin n → ℝ} {s : ℝ}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, u i ≤ v i)
    (hs : 0 < s) (norm : ∑ i, u i^2 = s^2) :
    (∑ i, (u i/s)^2) = 1 ∧ s^2 ≤ (∑ i, u i/s*v i)^2 := by
  constructor
  · simp only [div_pow]
    simp only [div_eq_mul_inv, ← sum_mul, norm, mul_inv_cancel₀ (by positivity : s^2 ≠ 0)]
  · have h : ∑ i, u i^2 ≤ ∑ i, u i*v i :=
      sum_le_sum fun i _ => by rw [sq]; exact mul_le_mul_of_nonneg_left (hv i) (hu i)
    rw [norm] at h
    have a : s ≤ (∑ i, u i*v i)/s := (le_div_iff₀ hs).mpr (by linarith)
    simp only [div_mul_eq_mul_div]
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [div_eq_mul_inv] at a
    nlinarith

theorem ceiling {n : ℕ} {u v : Fin n → ℝ}
    (h : ∑ i, u i^2 = 1) (hv : ∀ i, v i^2 ≤ 1) :
    (∑ i, u i*v i)^2 ≤ (n:ℝ) := by
  have k := sum_mul_sq_le_sq_mul_sq univ u v
  rw [h,one_mul] at k
  have f : ∑ i, v i^2 ≤ ∑ _i : Fin n, (1:ℝ) := sum_le_sum (fun i _ => hv i)
  simpa using k.trans f

theorem layer {a b n m : ℝ} (h : b ≤ a) (k : n ≤ m) :
    (a-b)*n ≤ (a-b)*m := mul_le_mul_of_nonneg_left k (by linarith)

theorem arctanFloor {t : ℝ} (h : 0 < t) :
    max (t/(1+t^2)) (π/2-1/t) ≤ arctan t := by
  apply max_le
  · have he : sin (arctan t)*cos (arctan t) = t/(1+t^2) := by
      rw [sin_arctan, cos_arctan,div_mul_div_comm,mul_one,
        Real.mul_self_sqrt (by positivity)]
    rw [← he]
    exact (mul_le_of_le_one_right (sin_arctan_nonneg.mpr h.le) (cos_le_one _)).trans
      (Real.sin_le (arctan_nonneg.mpr h.le))
  · have a := arctan_le_self (inv_nonneg.mpr h.le)
    rw [arctan_inv_of_pos h, inv_eq_one_div] at a
    linarith

/-- Integrating a positive Cauchy profile costs at most the edge loss. -/
theorem bin {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ht : 0 < t) (h : t ≤ x+y) :
    max (t/(1+t^2)) (π/2-1/t) ≤ arctan x + arctan y := by
  refine (arctanFloor ht).trans ?_
  by_cases c : x*y < 1
  · rw [arctan_add c]
    apply arctan_strictMono.monotone
    exact (le_div_iff₀ (by linarith : 0 < 1-x*y)).mpr (by nlinarith [mul_nonneg ht.le (mul_nonneg hx hy)])
  · have p : 0 < x := lt_of_le_of_ne hx (by intro u; rw [← u,zero_mul] at c; linarith)
    have q : x⁻¹ ≤ y := by
      rw [inv_eq_one_div, div_le_iff₀ p]
      nlinarith
    have a := arctan_strictMono.monotone q
    rw [arctan_inv_of_pos p] at a
    linarith [arctan_lt_pi_div_two t]

theorem span {x y t p q r w b : ℝ} (hw : 0 < w)
    (left : p ≤ q) (right : q ≤ r) (bound : w ≤ b)
    (hx : x = (q-p)/w) (hy : y = (r-q)/w) (ht : t = (r-p)/b) :
    0 ≤ x ∧ 0 ≤ y ∧ t ≤ x + y := by
  rw [hx,hy,ht, ← add_div,show q-p+(r-q) = r-p by ring]
  exact ⟨div_nonneg (by linarith) hw.le, div_nonneg (by linarith) hw.le,
    div_le_div_of_nonneg_left (by linarith) hw bound⟩

/-- Necessary condition on a pole approximation tested against a unit state.
    S = 1 + 2 i a is a contraction. -/
theorem unitarity {x y : ℝ} (s : (1-2*y)^2 + (2*x)^2 ≤ 1) :
    0 ≤ y ∧ y ≤ 1 := by constructor <;> nlinarith [sq_nonneg x]

theorem average {n : ℕ} {x y w : Fin n → ℝ}
    (s : ∀ i, (1-2*y i)^2 + (2*x i)^2 ≤ 1)
    (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1) :
    ∑ i, w i*y i ≤ 1 := by
  exact le_trans (sum_le_sum (fun i _ =>
    mul_le_of_le_one_right (hw i) (unitarity (s i)).2)) total.le

theorem positiveSum {n : ℕ} {a f : Fin n → ℝ} {c : ℝ}
    (h : ∀ j, c * (f j)^2 ≤ a j) :
    c * ∑ j, (f j)^2 ≤ ∑ j, a j := by
  rw [mul_sum]
  exact sum_le_sum (fun j _ => h j)

theorem excess {v p r y : ℝ} (h : v*r*p ≤ y) (hv : 0 < v*r)
    (cap : y ≤ 1) : p ≤ 1/(v*r) := by
  rw [le_div_iff₀ hv]
  nlinarith

/-- Sign symmetry removes off-diagonal second moments. -/
theorem reflect (x y : ℝ) : ((x+y)^2+(x-y)^2)/2 = x^2+y^2 := by ring

theorem fourier {n : ℕ} {a w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (total : ∑ i, w i = 1) :
    1 - (∑ i, w i*(a i)^2)/2 ≤ ∑ i, w i*cos (a i) := by
  have h : ∑ i, w i*(1-(a i)^2/2) ≤ ∑ i, w i*cos (a i) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left one_sub_sq_div_two_le_cos (hw i)
  simp only [mul_sub,mul_one,← mul_div_assoc] at h
  simp only [div_eq_mul_inv,sum_sub_distrib,
    total,← sum_mul] at h
  simpa only [div_eq_mul_inv] using h

theorem rms {n : ℕ} {x w : Fin n → ℝ} {u : ℝ} (hw : ∀ i, 0 ≤ w i)
    (mass : ∑ i, w i = 1) (hu : 0 < u) (power : ∑ i, w i*x i^2 ≤ u^2) :
    ∑ i, w i*x i ≤ u := by
  have h : ∑ i, w i*x i*(2*u) ≤ ∑ i, (w i*x i^2 + w i*u^2) :=
    sum_le_sum (fun i _ => by nlinarith [mul_nonneg (hw i) (sq_nonneg (x i-u))])
  rw [sum_add_distrib,← sum_mul,← sum_mul,mass] at h
  nlinarith

theorem spread {E W u d a : ℝ} (hd : 0 < d) (h : 1 - E^2*W^2/(2*d) ≤ a)
    (upper : a ≤ u) : 2*d*(1-u) ≤ E^2*W^2 := by
  have t : 1-u ≤ E^2*W^2/(2*d) := by linarith
  rw [le_div_iff₀ (by positivity : 0 < 2*d)] at t
  linarith
end PoleLaw
