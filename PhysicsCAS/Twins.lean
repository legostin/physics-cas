module

public import PhysicsCAS.Hessian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! Differences invisible to the linearized fields, and finite-time comparison. -/
@[expose] public section
noncomputable section
namespace TwinLaw
open Real Finset Polygon
set_option maxHeartbeats 2000000

/-- Algebraic reconstruction of the two phase rings. -/
theorem cosine (x y a : ℝ) :
    (cos (2*(x-y)-a) + cos (2*(x+y)+a))/2 = cos (2*x)*cos (2*y+a) := by
  rw [show 2*(x-y)-a = 2*x-(2*y+a) by ring,
      show 2*(x+y)+a = 2*x+(2*y+a) by ring, cos_sub,cos_add (2*x) (2*y+a)]
  ring

theorem sine (x y a : ℝ) :
    (cos (2*(x-y)-a) - cos (2*(x+y)+a))/2 = sin (2*x)*sin (2*y+a) := by
  rw [show 2*(x-y)-a = 2*x-(2*y+a) by ring,
      show 2*(x+y)+a = 2*x+(2*y+a) by ring, cos_sub,cos_add (2*x) (2*y+a)]
  ring

theorem cancel {m : ℕ} (hm : 0 < m) (n : ℤ) (h : ¬(m:ℤ) ∣ n) (y : ℝ) :
    ∑ i ∈ range m, sin ((n:ℝ)*(y+angle m i)) = 0 := by
  have hp : 0 < (m:ℝ) := by positivity
  let a := (n:ℝ)*(2*π/m)
  have neq (q : ℤ) : a ≠ q * (2*π) := by
    intro e
    apply h
    refine ⟨q, ?_⟩
    have pos := pi_pos
    dsimp [a] at e
    field_simp at e
    exact_mod_cast e
  have hz : sin (m*a/2) = 0 := by
    convert sin_int_mul_pi n using 2
    unfold a
    field_simp
  have f := sum_sin m neq (n*y)
  rw [hz, zero_mul, zero_div] at f
  convert f using 1
  apply sum_congr rfl
  intro i _
  congr 1
  unfold a angle
  ring

theorem selected {m : ℕ} (hm : 0<m) (y : ℝ) :
    ∑ i ∈ range m, sin (m*(y+angle m i)) = m*sin (m*y) := by
  have f (i : ℕ) : sin (m*(y+angle m i)) = sin (m*y) := by
    convert sin_add_nat_mul_two_pi (m*y) i using 2
    unfold angle
    have hm' : 0 < (m:ℝ) := by positivity
    field_simp
  simp_rw [f]
  simp

theorem fifth (x : ℝ) :
    sin (5*x) - 5*sin (3*x) + 10*sin x = 16*sin x ^ 5 := by
  rw [show 5*x=3*x+2*x by ring, sin_add, sin_three_mul,cos_three_mul,
    sin_two_mul,cos_two_mul_eq_one_sub]
  linear_combination
    (8*sin x*cos x^2-8*sin x^3+2*sin x) * (sin_sq_add_cos_sq x)

def power (t a : ℝ) (k : ℕ) := ∑ i ∈ range 5, (t*sin (a+angle 5 i))^k

theorem low (t a : ℝ) (k : ℕ) (h : k < 5) :
    power t a k = power (-t) a k := by
  have u := cancel (m:=5) (by decide) 1 (by decide) a
  have v := cancel (m:=5) (by decide) 3 (by decide) a
  norm_num only [Int.cast_one,Int.cast_ofNat,one_mul] at u v
  simp_rw [Real.sin_three_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at v
  unfold power
  simp_rw [mul_pow,← Finset.mul_sum]
  interval_cases k <;> norm_num
  · rw [u]
    ring
  · rw [u] at v
    have hv : ∑ i ∈ range 5, sin (a+angle 5 i)^3 = 0 := by linarith
    exact Or.inr hv
  · left
    ring

theorem first (t a : ℝ) : power t a 5 - power (-t) a 5 = 5/8*t^5*sin (5*a) := by
  have u := cancel (m:=5) (by decide) 1 (by decide) a
  have v := cancel (m:=5) (by decide) 3 (by decide) a
  have z := selected (m:=5) (by decide) a
  norm_num only [Int.cast_one,Int.cast_ofNat,Nat.cast_ofNat,one_mul] at u v z
  have h := Finset.sum_congr (s₁:=range 5) rfl (fun i _ => fifth (a+angle 5 i))
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at h
  rw [u,v,z] at h
  unfold power
  simp_rw [mul_pow,← Finset.mul_sum]
  linear_combination -t^5/8 * h

/-- The order-six angular witness is the exact fifth moment of log radii. -/
theorem witness (b x y : ℝ) :
    power (b * sin (2*x)) (2*y) 5 - power (-(b * sin (2*x))) (2*y) 5 =
      (5/8)*b^5*sin (2*x)^5*sin (10*y) := by
  rw [first,mul_pow]
  ring_nf

/-- The removable ratio sin(k t)/sin(t) as a polynomial on the circle. -/
def quotient (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ range n, cos ((2*(i:ℝ)+1-n)*t)

theorem factor (n : ℕ) (t : ℝ) :
    sin t * quotient n t = sin (n*t) := by
  unfold quotient
  let f (i : ℕ) := sin ((2*(i:ℝ)-n)*t)/2
  rw [Finset.mul_sum]
  calc
    _ = ∑ i ∈ range n, (f (i+1) - f i) := by
      apply sum_congr rfl
      intro i _
      unfold f
      push_cast
      rw [show (2*((i:ℝ)+1)-n)*t = (2*(i:ℝ)+1-n)*t + t by ring,
        show (2*(i:ℝ)-n)*t = (2*(i:ℝ)+1-n)*t - t by ring,
        sin_add,sin_sub]
      ring
    _ = _ := by
      rw [Finset.sum_range_sub]
      simp [f,show 2*(n:ℝ)-n = (n:ℝ) by ring]
      ring

theorem quotient_le (n : ℕ) (t : ℝ) : |quotient n t| ≤ n := by
  unfold quotient
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum (fun i _ => abs_cos_le_one _)).trans (by simp))

theorem diff_quotient (n : ℕ) (t u : ℝ) :
    |quotient n t - quotient n u| ≤ n*((n:ℝ)-1)*|t-u| := by
  unfold quotient
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ ∈ range n, ((n:ℝ)-1)*|t-u| := by
      refine sum_le_sum fun i hi => ?_
      apply (Real.abs_cos_sub_cos_le _ _).trans
      rw [← mul_sub,abs_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      have h : (i:ℝ)+1 ≤ n := by exact_mod_cast Finset.mem_range.mp hi
      have a : 0 ≤ (i:ℝ) := by positivity
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    _ = _ := by simp [mul_assoc]

/-- A common geometric ratio absorbs both losses of degree after division. -/
theorem tail {x : ℝ} (hx : 0 ≤ x) (h : 4*x ≤ 1)
    {d m : ℕ} (hd : m<d) (j : ℕ) :
    ((d:ℝ)+j)*(d+(j:ℝ)-m)*x^j ≤ d*((d:ℝ)-m) := by
  have hm : (m:ℝ)+1 ≤ d := by exact_mod_cast hd
  induction j with
  | zero => simp
  | succ j ih =>
    have a : (d:ℝ)+j+1 ≤ 2*(d+(j:ℝ)) := by linarith [Nat.cast_nonneg (α:=ℝ) j, Nat.cast_nonneg (α:=ℝ) m]
    have b : (d:ℝ)+j+1-m ≤ 2*(d+(j:ℝ)-m) := by linarith [Nat.cast_nonneg (α:=ℝ) j]
    have k := mul_le_mul a b (by linarith [Nat.cast_nonneg (α:=ℝ) j]) (by positivity)
    push_cast
    rw [← add_assoc, pow_succ]
    refine (mul_le_mul_of_nonneg_right k (by positivity : 0≤x^j*x)).trans ?_
    rw [show 2*((d:ℝ)+j) * (2*(d+(j:ℝ)-m)) * (x^j*x) =
      ((d:ℝ)+j)*(d+(j:ℝ)-m)*x^j*(4*x) by ring]
    have c : 0 ≤ d+(j:ℝ)-m := by linarith [Nat.cast_nonneg (α:=ℝ) j]
    exact (mul_le_of_le_one_right (by positivity) h).trans ih

theorem zeros {x y b R E : ℝ} (hb : 0<b) (h : R≠0)
    (law : E = b^5 * sin (2*x)^5 * sin (10*y) * R) :
    E=0 ↔ sin (2*x)=0 ∨ sin (10*y)=0 := by
  rw [law]
  simp [mul_eq_zero,h,hb.ne']

theorem positive {r upper base value : ℝ} (hr : 0<r)
    (h : upper < -base) (err : |value-base| ≤ upper) :
    0 < -r*value := by
  exact mul_pos_of_neg_of_neg (by linarith) (by linarith [(abs_le.mp err).2])

/-- Exact comparison of two solutions, given bounds from the scalar Green functions. -/
theorem compare {X Y a b u v w s t : ℝ}
    (hx : X ≤ s*(u*X+v*Y+a)) (hy : Y ≤ t*(v*X+w*Y+b))
    (hs : 0≤s) (ht : 0≤t) (hv : 0≤v)
    (hp : 0≤1-s*u) (hq : 0≤1-t*w)
    (hd : 0<(1-s*u)*(1-t*w)-s*t*v^2) :
    X ≤ s*(a*(1-t*w)+t*v*b)/((1-s*u)*(1-t*w)-s*t*v^2) ∧
    Y ≤ t*(b*(1-s*u)+s*v*a)/((1-s*u)*(1-t*w)-s*t*v^2) := by
  constructor
  · apply (le_div_iff₀ hd).2
    linarith only [mul_le_mul_of_nonneg_right hx hq,
      mul_le_mul_of_nonneg_right hy (mul_nonneg hs hv)]
  · apply (le_div_iff₀ hd).2
    linarith only [mul_le_mul_of_nonneg_right hy hp,
      mul_le_mul_of_nonneg_right hx (mul_nonneg ht hv)]

/-- A continuous nonzero germ remains after removing x^5 y. -/
theorem sixth (R : ℝ × ℝ → ℝ) (b : ℝ) (h : ContinuousAt R (0,0))
    (hb : b ≠ 0) (hr : R (0,0) ≠ 0) :
    ∃ D : ℝ × ℝ → ℝ, ContinuousAt D (0,0) ∧
      D (0,0) = 320*b^5*R (0,0) ∧ D (0,0) ≠ 0 ∧
      ∀ x y, b^5*sin (2*x)^5*sin (10*y)*R (x,y) = x^5*y*D (x,y) := by
  have sinc_eq (x : ℝ) : sin x = x * sinc x := by
    by_cases h' : x = 0
    · simp [h']
    rw [sinc_of_ne_zero h']
    field_simp
  refine ⟨fun p => 320*b^5*sinc (2*p.1)^5*sinc (10*p.2)*R p, ?_, ?_, ?_, ?_⟩
  · fun_prop
  · simp
  · simp [hb,hr]
  · intro x y
    rw [sinc_eq (2*x),sinc_eq (10*y)]
    ring

/-- The two sine readouts have different Lipschitz constants in the fast tube. -/
theorem signal {P X Y U V : ℝ} (h : 0 < P) :
    |P^2*sin (X/P)*sin (Y/P) - P^2*sin (U/P)*sin (V/P)| ≤
      P * |X-U| + |U| * |Y-V| := by
  rw [show P^2*sin (X/P)*sin (Y/P) - P^2*sin (U/P)*sin (V/P) =
    P^2*(sin (X/P)-sin (U/P))*sin (Y/P)+P^2*sin (U/P)*(sin (Y/P)-sin (V/P)) by ring]
  apply le_trans (abs_add_le _ _)
  simp only [abs_mul,abs_pow,abs_of_pos h]
  apply add_le_add
  · have a := abs_sin_sub_sin_le (X/P) (U/P)
    rw [← sub_div,abs_div,abs_of_pos h] at a
    exact (mul_le_mul (mul_le_mul_of_nonneg_left a (sq_nonneg P)) (abs_sin_le_one _)
      (abs_nonneg _) (by positivity)).trans (by field_simp; exact le_rfl)
  · have a := abs_sin_sub_sin_le (Y/P) (V/P)
    rw [← sub_div,abs_div,abs_of_pos h] at a
    have e : |sin (U/P)| ≤ |U|/P := by
      simpa [abs_div,abs_of_pos h] using abs_sin_le_abs (x:=U/P)
    exact (mul_le_mul (mul_le_mul_of_nonneg_left e (sq_nonneg P)) a
      (abs_nonneg _) (by positivity)).trans (by field_simp; exact le_rfl)

theorem weight {z : ℝ} (hz : 1 ≤ z) {i j m : ℕ} (h : m+j ≤ i) :
    z^m ≤ z^i * (z⁻¹)^j := by
  have hp : 0 < z := by linarith
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), ← pow_add]
  exact pow_le_pow_right₀ hz h

/-- Only monomials at absolute frequency at least m are kept.
This two-sided bound may be used even before the phase average. -/
theorem weighted {z : ℝ} (hz : 1 ≤ z) (b m : ℕ) :
    (∑ i ∈ range (b+1), if m + (b-i) ≤ i ∨ m + i ≤ b-i then
      z^m*(b.choose i:ℝ) else 0) ≤ 2 * (z+z⁻¹)^b := by
  have hp : 0 < z := by linarith
  rw [show 2 * (z+z⁻¹)^b = (z+z⁻¹)^b + (z⁻¹+z)^b by rw [add_comm (z⁻¹),two_mul],
      add_pow, add_pow, ← Finset.sum_add_distrib]
  apply sum_le_sum
  intro i _
  split
  · rename_i h
    rcases h with h|h
    · exact (mul_le_mul_of_nonneg_right (weight hz h) (by positivity)).trans
        (le_add_of_nonneg_right (by positivity))
    · rw [mul_comm (z⁻¹ ^ i)]
      exact (mul_le_mul_of_nonneg_right (weight hz h) (by positivity)).trans
        (le_add_of_nonneg_left (by positivity))
  · positivity

end TwinLaw
