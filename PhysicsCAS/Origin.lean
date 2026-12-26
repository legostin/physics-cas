module

public import PhysicsCAS.Levels

/-! Conditional local tests of actions with a common geometric mode. -/
@[expose] public section
noncomputable section
namespace OriginLaw

/-- The Einstein kinetic factor for the logarithmic volume and shape direction. -/
theorem kinetic (h v : ℝ) :
    h - v^2 + (3/2 : ℝ)*v^2 = (2*h+v^2)/2 := by ring

/-- A state matrix element of the scalar force, with common light fraction z. -/
theorem ratio (a b x y z p : ℝ)
    (hx : p*x = p + 4*z*a) (hy : p*y = p + 4*z*b)
    (hxy : 0 < x + y) (hp : 0 < p) :
    2*(x-y)/(x+y) = (4*z*(a-b))/(p+4*z*((a+b)/2)) := by
  have hm : 0 < p+4*z*((a+b)/2) := by
    have := mul_pos hp hxy
    linarith
  rw [div_eq_div_iff hxy.ne' hm.ne']
  linear_combination (2*y)*hx - (2*x)*hy

/-- On a positive denominator, the preimage of an interval is a pair of half-lines. -/
theorem band (p a b z l u : ℝ) (h : 0 < p+b*z) :
    (l ≤ a*z/(p+b*z) ∧ a*z/(p+b*z) ≤ u) ↔
    ((l*b-a)*z ≤ -l*p ∧ (a-u*b)*z ≤ u*p) := by
  rw [le_div_iff₀ h, div_le_iff₀ h]
  constructor <;> rintro ⟨hl,hu⟩ <;> constructor <;> linarith

theorem monotone (p a b z t : ℝ) (hz : p+b*z ≠ 0) (ht : p+b*t ≠ 0) :
    a*t/(p+b*t)-a*z/(p+b*z) = a*p*(t-z)/((p+b*t)*(p+b*z)) := by
  rw [div_sub_div _ _ ht hz]
  congr 1
  ring

/-- Weighted mixtures of states respect the same local scalar response. -/
theorem gap (m h z p u v : ℝ) (hm : 0 < m) (hh : 0 < h) (hp : 0 < p) :
    let y := (m*u+h*v)/(m+h)
    ((m+h)*(1+4*z*y/p)-m*(1+4*z*u/p))/h = 1+4*z*v/p := by
  dsimp
  have := add_pos hm hh
  field_simp
  ring

/-- A composition bound valid for a continuum of couplings and charge tables.
    The variables q and a are matter and electromagnetic sensitivities. -/
theorem envelope (D e V qE aE qd ad qm am : ℝ)
    (hmin : 5 ≤ |D|) (hmax : |D| ≤ 42) (he : |e| ≤ 6) (hv : |V| ≤ 6)
    (hq : 0.91 ≤ |1-qE|) (ha : |aE| ≤ 0.002)
    (hqd : 0.0027 ≤ |qd|) (had : |ad| ≤ 0.002)
    (hqm : |1-qm| ≤ 1) (ham : |am| ≤ 0.004) :
    1.5 ≤ |D*(1-qE)+e*aE-V/2| ∧
    0.0015 ≤ |-D*qd+e*ad| ∧
    |D*(1-qm)+e*am-V/2| ≤ 46 := by
  have hE : 5*0.91 ≤ |D*(1-qE)| := by
    rw [abs_mul]
    exact mul_le_mul hmin hq (by norm_num) (abs_nonneg _)
  have hD : 5*0.0027 ≤ |-D*qd| := by
    rw [abs_mul, abs_neg]
    exact mul_le_mul hmin hqd (by norm_num) (abs_nonneg _)
  have hM : |D*(1-qm)| ≤ 42*1 := by
    rw [abs_mul]
    exact mul_le_mul hmax hqm (abs_nonneg _) (by norm_num)
  have bound : ∀ x r : ℝ, |x| ≤ r → |e*x| ≤ 6*r := by
    intro x r h
    rw [abs_mul]
    exact mul_le_mul he h (abs_nonneg _) (by norm_num)
  have half : |V/2| ≤ 3 := by
    rw [abs_div, abs_of_pos (show (0:ℝ)<2 by norm_num)]
    linarith
  have back : ∀ x y : ℝ, |x| ≤ |x+y| + |y| := by
    intro x y
    simpa using abs_sub (x+y) y
  refine ⟨?_,?_,?_⟩
  · have r := back (D*(1-qE)+e*aE) (-(V/2))
    rw [abs_neg, ← sub_eq_add_neg] at r
    linarith [back (D*(1-qE)) (e*aE), bound _ _ ha]
  · linarith [back (-D*qd) (e*ad), bound _ _ had]
  · linarith [abs_sub (D*(1-qm)+e*am) (V/2), abs_add_le (D*(1-qm)) (e*am), bound _ _ ham]

/-- Uniform obstruction. p is the kinetic normalization, s the source charge,
    d the contrast and m the mean. No fit of any of these inputs is used. -/
theorem obstruction (p s d m z y : ℝ) (hp : |p| ≤ 48) (hs : 1.5 ≤ |s|)
    (hd : 0.0015 ≤ |d|) (hm : |m| ≤ 46) (hz : 0 ≤ z)
    (hy : y*(p+4*z*s*m) = 4*z*s*d) :
    0.0015*z ≤ (8+46*z)*|y| := by
  have s0 : 0 < |s| := by linarith
  have z4 : 0 ≤ 4*z := by positivity
  have h : |p+4*z*s*m| ≤ 4*|s| * (8+46*z) := by
    have h1 := abs_add_le p (4*z*s*m)
    rw [abs_mul (4*z*s), abs_mul (4*z), abs_of_nonneg z4] at h1
    linarith [mul_le_mul_of_nonneg_left hm (mul_nonneg z4 s0.le)]
  have he := congrArg (fun v : ℝ => |v|) hy
  rw [abs_mul y, abs_mul (4*z*s), abs_mul (4*z), abs_of_nonneg z4] at he
  apply le_of_mul_le_mul_left _ (show 0 < 4*|s| by positivity)
  linarith only [he, mul_le_mul_of_nonneg_left h (abs_nonneg y),
    mul_le_mul_of_nonneg_left hd (mul_nonneg z4 s0.le)]

/-- Uniform bound for any nonzero colour power in the six-direction library. -/
theorem common (K C e V qE aE qd ad qm am p z y : ℝ)
    (hk : 5 ≤ K) (hk' : K ≤ 7) (hc : 1 ≤ |C|) (hc' : |C| ≤ 6)
    (he : |e| ≤ 6) (hv : |V| ≤ 6)
    (hq : 0.91 ≤ |1-qE|) (ha : |aE| ≤ 0.002)
    (hqd : 0.0027 ≤ |qd|) (had : |ad| ≤ 0.002)
    (hqm : |1-qm| ≤ 1) (ham : |am| ≤ 0.004) (hp : |p| ≤ 48) (hz : 0 ≤ z)
    (hy : let D := -K*C
          let s := D*(1-qE)+e*aE-V/2
          let d := -D*qd+e*ad
          let m := D*(1-qm)+e*am-V/2
          y*(p+4*z*s*m) = 4*z*s*d) :
    0.0015*z ≤ (8+46*z)*|y| := by
  have hk0 : 0 ≤ K := by linarith
  have lo : 5 ≤ |-K*C| := by
    rw [abs_mul, abs_neg, abs_of_nonneg hk0]
    simpa using mul_le_mul hk hc (by norm_num) hk0
  have hi : |-K*C| ≤ 42 := by
    rw [abs_mul, abs_neg, abs_of_nonneg hk0]
    linarith [mul_le_mul hk' hc' (abs_nonneg _) (show (0:ℝ) ≤ 7 by norm_num)]
  obtain ⟨hs,hd,hm⟩ := envelope _ _ _ _ _ _ _ _ _ lo hi he hv hq ha hqd had hqm ham
  exact obstruction _ _ _ _ _ _ hp hs hd hm hz hy

theorem full (y : ℝ) (h : (0.0015 : ℝ)*1 ≤ (8+46*1)*|y|) :
    1/36000 ≤ |y| := by linarith

theorem suppressed (z y : ℝ) (hz : 0 ≤ z) (hy : |y| ≤ 9.1/10^15)
    (h : 0.0015*z ≤ (8+46*z)*|y|) : z < 4.86/10^11 := by
  linarith [mul_le_mul_of_nonneg_left hy (show 0 ≤ 8+46*z by positivity)]

end OriginLaw
