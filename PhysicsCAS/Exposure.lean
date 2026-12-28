module

public import PhysicsCAS.Radiative
public import PhysicsCAS.Virial
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Finite-amplitude tests for a clock and two periodic fields. -/
@[expose] public section
noncomputable section
namespace ExposureLaw
open Real Set
set_option maxHeartbeats 1600000

theorem chord {x : ℝ} (h : |x| ≤ π) :
    4/π^2*x^2 ≤ 2*(1-cos x) := by
  have e := cos_le_one_sub_mul_cos_sq h
  rw [div_eq_mul_inv] at e ⊢
  linarith

theorem taylor {x z : ℝ} (h : x^2 ≤ z) :
    (1-z/12)*x^2 ≤ 2*(1-cos x) := by
  linarith [mul_le_mul_of_nonneg_right h (sq_nonneg x),
    cos_le_one_sub_sq_div_two_add_pow_four x]

/-- The hard phase and one soft reference wave can pay for a negative mode. -/
theorem absorb (x y : ℝ) (m : ℤ) :
    1-cos (m*x+y) ≤ 5*(m:ℝ)^2*(1-cos x)+5/4*(1-cos y) := by
  have h := (CasimirLaw.sumAngle (m*(x/2)) (y/2)).trans
    (add_le_add (CasimirLaw.sineInt (x/2) m) le_rfl)
  rw [← mul_div_assoc, ← add_div] at h
  have e := pow_le_pow_left₀ (abs_nonneg _) h 2
  have q : ∀ a b : ℝ, (a+b)^2 ≤ 5*a^2+5/4*b^2 := fun a b => by
    nlinarith [sq_nonneg (4*a-b)]
  have h1 := e.trans (q _ _)
  have half (z : ℝ) : sin (z/2)^2 = (1-cos z)/2 := by
    rw [sin_sq_eq_half_sub, show 2*(z/2)=z by ring]
    ring
  rw [sq_abs,mul_pow,sq_abs,sq_abs,sq_abs,half,half,half] at h1
  linarith

theorem share (x y : ℝ) {r : ℝ} (hr : 0 < r) :
    (1-r)*y^2-(1/r-1)*x^2 ≤ (x+y)^2 := by
  field_simp
  linarith [sq_nonneg (x+r*y)]

theorem cross (x y : ℝ) : (x+y)^2 ≤ 2*(x^2+y^2) := by
  linarith [sq_nonneg (x-y)]

theorem phaseWork {z : ℝ} (hz : |z| ≤ π) :
    |z*sin z| ≤ 2*(1-cos z) := by
  wlog h : 0 ≤ z
  · simpa using this (z:= -z) (by simpa using hz) (by linarith)
  rw [abs_of_nonneg h] at hz
  let f (t : ℝ) := t*cos t-sin t
  have df (t : ℝ) : HasDerivAt f (-t*sin t) t := by
    unfold f
    convert ((hasDerivAt_id' t).mul (hasDerivAt_cos t)).sub (hasDerivAt_sin t) using 1
    ring
  have p := EvolveLaw.decrease (T:=z/2) (by positivity) df (by
    intro t ht
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.1)
      (sin_nonneg_of_nonneg_of_le_pi ht.1 (by linarith [ht.2])))
  simp [f] at p
  have q := mul_le_mul_of_nonneg_left p
    (sin_nonneg_of_nonneg_of_le_pi (x:=z/2) (by positivity) (by linarith))
  have eq := sin_two_mul (z/2)
  have er := sin_sq_eq_half_sub (z/2)
  rw [show 2*(z/2)=z by ring] at eq er
  rw [abs_of_nonneg (mul_nonneg h (sin_nonneg_of_nonneg_of_le_pi h hz)),eq]
  linarith

theorem diagonal (a x y : ℝ) (n : ℤ) :
    |a*((n:ℝ)*(cos x*sin y+sin x*cos y))| ≤ |a| * |(n:ℝ)*(x+y)| := by
  rw [abs_mul,abs_mul,abs_mul,add_comm (cos x*sin y),← sin_add]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left abs_sin_le_abs (abs_nonneg _)) (abs_nonneg _)

theorem gradient (x y : ℝ) :
    (cos x*sin y)^2+(sin x*cos y)^2 ≤ 1 := by
  rw [mul_pow,mul_pow]
  have a := sin_sq_add_cos_sq x
  have b := sin_sq_add_cos_sq y
  nlinarith [mul_nonneg (sq_nonneg (sin x)) (sq_nonneg (sin y)),
    mul_nonneg (sq_nonneg (cos x)) (sq_nonneg (cos y)),
    congrArg (fun z : ℝ => z*(sin y^2+cos y^2)) a]

theorem signal (x y : ℝ) :
    2*|sin x*sin y| ≤ x^2+y^2 := by
  rw [abs_mul]
  have h := mul_le_mul (abs_sin_le_abs (x:=x)) (abs_sin_le_abs (x:=y))
    (abs_nonneg _) (abs_nonneg _)
  have q := sq_nonneg (|x|-|y|)
  nlinarith [sq_abs x,sq_abs y]

theorem ellipse {x y a b : ℝ} (ha : 0<a) (hb : 0<b)
    (h : x^2/a^2+y^2/b^2 ≤ 1) : 2*|x*y| ≤ a*b := by
  field_simp at h
  rw [abs_mul]
  have q := sq_nonneg (b*|x|-a*|y|)
  rw [sub_sq, mul_pow, mul_pow, sq_abs, sq_abs] at q
  apply (mul_le_mul_iff_right₀ (mul_pos ha hb)).mp
  linarith

theorem fit {g a b z : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b=1)
    {u v w : ℝ} (hu : 2*|u| ≤ z) (hv : 2*|v| ≤ z) (hw : 2*|w| ≤ z)
    (obs : g ≤ v-(a*u+b*w)) : g ≤ z := by
  have hu' : -z ≤ 2*u := by linarith [neg_le_abs u]
  have hw' : -z ≤ 2*w := by linarith [neg_le_abs w]
  linarith [le_abs_self v, mul_le_mul_of_nonneg_left hu' ha,
    mul_le_mul_of_nonneg_left hw' hb, congrArg (fun x : ℝ => z*x) h]

theorem cut {x y K k : ℝ} (p : 0 < x) (q : 0 < y)
    (hh : 0 ≤ K) (hk : K ≤ k) (prod : K*y^5 ≤ k*x^5)
    {j : ℕ} (hj : j ≤ 5) : K*y^j ≤ k*x^j := by
  rcases le_total y x with h|h
  · exact mul_le_mul hk (pow_le_pow_left₀ q.le h j) (by positivity) (hh.trans hk)
  apply (mul_le_mul_iff_left₀ (pow_pos p (5-j))).mp
  have u := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le h (5-j))
    (show 0 ≤ K*y^j by positivity)
  refine u.trans ?_
  rw [mul_assoc,mul_assoc,← pow_add,← pow_add,Nat.add_sub_of_le hj]
  exact prod

theorem direction {x a b w : ℝ} (hb : 0 < b)
    (hx : 0 ≤ x) (bound : x ≤ -a+w*b) : a/b ≤ w := by
  rw [div_le_iff₀ hb]
  linarith

/-- A stabilization threshold and a common gravity coefficient. -/
theorem reduced {D H M F A : ℝ} (d : ℕ) (md : 0 < M) (hh : 0 ≤ H)
    (hf : 0 ≤ F) (hm : H ≤ D) (stable : F*M^4 ≤ H^4)
    (action : (D^4)^(d+2) ≤ A*(M^4)^d) :
    F^(d+2)*M^8 ≤ A := by
  have h := stable.trans (pow_le_pow_left₀ hh hm 4)
  have u := (pow_le_pow_left₀ (by positivity) h (d+2)).trans action
  rw [mul_pow, pow_add (M^4),← mul_assoc, mul_right_comm,← pow_mul] at u
  exact (mul_le_mul_iff_left₀ (pow_pos (pow_pos md 4) d)).mp u

/-- Bound a signed measurement after subtracting the fitted affine part. -/
theorem exposure {f g h x y z l m n t s d : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (fast₁ : |f| ≤ l) (fast₂ : |g| ≤ m) (fast₃ : |h| ≤ n)
    (slow : |y-((1-t)*x+t*z)| ≤ s)
    (measure : d ≤ y+g-((1-t)*(x+f)+t*(z+h))) :
    d ≤ s+m+((1-t)*l+t*n) := by
  linarith [le_abs_self g, le_abs_self (y-((1-t)*x+t*z)),
    mul_le_mul_of_nonneg_left ((neg_le_abs _).trans fast₁) (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left ((neg_le_abs _).trans fast₃) ht.1]

/-- Accounting identity behind the uniform-window test. -/
theorem byParts {v m : ℝ → ℝ} {t k x f d : ℝ}
    (hv : HasDerivAt v (-k*x-f) t) (hm : HasDerivAt m d t) :
    HasDerivAt (fun u => v u*m u) (-k*(x*m t)+(v t*d-f*m t)) t := by
  convert hv.mul hm using 1
  ring

theorem ellipseForce (a b x y : ℝ) :
    (a*x+b*y)^2 ≤ (a^2+b^2)*(x^2+y^2) := by
  linarith [sq_nonneg (a*y-b*x)]

theorem mixture {x y a b m : ℝ} (hx : 0 ≤ x) (h : x+y ≤ m)
    (hb : 0 ≤ b) (ha : a ≤ b) : a*x+b*y ≤ b*m := by
  linarith [mul_le_mul_of_nonneg_right ha hx, mul_le_mul_of_nonneg_left h hb]

end ExposureLaw
