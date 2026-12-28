module

public import PhysicsCAS.Hierarchy

/-! Continuous tests for two normal modes and an unknown symmetric traceless coupling.
The matrix order is (slow cosine, slow sine, fast cosine, fast sine). -/

@[expose] public section
noncomputable section
namespace MixingLaw
open BudgetLaw

def two (a b c x y : ℝ) := a*x^2+2*b*x*y+c*y^2

theorem binary {a b c x y : ℝ} (h : 0 < a) (k : 0 < a*c-b*b)
    (s : x ≠ 0 ∨ y ≠ 0) : 0 < two a b c x y := by
  unfold two
  by_cases r : y = 0
  · have u := s.resolve_right (not_not.mpr r)
    simp only [r]
    nlinarith only [mul_pos h (sq_pos_of_ne_zero u)]
  apply pos_of_mul_pos_right _ h.le
  linarith only [sq_nonneg (a*x+b*y), mul_pos k (sq_pos_of_ne_zero r)]

/-- Complete both squares in one block, with the cross term left as a linear form. -/
theorem complete (a b c x y G I : ℝ) :
    a*((a*c-b*b)*(two a b c x y+2*(x*G+y*I))+two c (-b) a G I) =
    (a*c-b*b)*(a*x+b*y+G)^2 + ((a*c-b*b)*y+a*I-b*G)^2 := by
  unfold two
  ring

def four (a b c d e f g h i j x y z t : ℝ) :=
    two a b c x y + 2*(x*(g*z+h*t)+y*(i*z+j*t)) + two d e f z t

theorem schur {a b c d e f g h i j u v w k x y z t : ℝ}
    (hu : u = a*c-b*b)
    (hv : v = u*d-(c*g*g-2*b*g*i+a*i*i))
    (hw : w = u*e-(c*g*h-b*(g*j+h*i)+a*i*j))
    (hk : k = u*f-(c*h*h-2*b*h*j+a*j*j))
    (ha : 0 < a) (h₁ : 0 < u) (h₂ : 0 < v) (h₃ : w*w < v*k)
    (s : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ t ≠ 0) :
    0 < four a b c d e f g h i j x y z t := by
  by_cases q : z ≠ 0 ∨ t ≠ 0
  · have p := binary h₂ (sub_pos.mpr h₃) q
    let G := g*z+h*t
    let I := i*z+j*t
    have r : two v w k z t = u*two d e f z t - two c (-b) a G I := by
      dsimp [two,G,I]
      rw [hv, hw, hk]
      ring
    rw [r] at p
    have l := complete a b c x y G I
    rw [←hu] at l
    change 0 < two a b c x y + 2*(x*G+y*I) + two d e f z t
    apply pos_of_mul_pos_right _ h₁.le
    apply pos_of_mul_pos_right _ ha.le
    linarith only [l,mul_pos ha p, mul_nonneg h₁.le (sq_nonneg (a*x+b*y+G)),
      sq_nonneg (u*y+a*I-b*G)]
  · push Not at q
    have r : x ≠ 0 ∨ y ≠ 0 := by simp_all
    simp only [four,q.1,q.2,mul_zero,add_zero,show two d e f 0 0 = 0 by simp [two]]
    exact binary ha (hu ▸ h₁) r

/-- Supremum over a disk, with a separate nonnegative second coordinate. -/
theorem disk {x y u v : ℝ} (h : u^2+v^2 ≤ 1) :
    u*x+v*y ≤ Real.sqrt (x^2+y^2) := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity)]
  linarith only [sq_nonneg (u*y-v*x),
    mul_le_mul_of_nonneg_right h (show 0 ≤ x^2+y^2 by positivity)]

theorem direction {x y : ℝ} (h : 0 ≤ y) :
    ∃ s k : ℝ, -1 ≤ s ∧ s ≤ 1 ∧ 0 ≤ k ∧ x = 2*s*k ∧ y = (1-s^2)*k ∧
      Real.sqrt (x^2+y^2) = (1+s^2)*k := by
  let r := Real.sqrt (x^2+y^2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2=x^2+y^2 := Real.sq_sqrt (by positivity)
  by_cases t : r+y=0
  · have e : r = 0 := by linarith
    have f : x = 0 := by nlinarith [sq_nonneg y]
    have g : y = 0 := by linarith
    exact ⟨0,0,by norm_num [f,g]⟩
  have d : 0 < r+y := lt_of_le_of_ne (by positivity) (Ne.symm t)
  have z : x^2=(r-y)*(r+y) := by linarith only [hr2]
  have k : x^2/(r+y) = r-y := (div_eq_iff t).mpr z
  refine ⟨x/(r+y),(r+y)/2, (le_div_iff₀ d).mpr ?_, (div_le_iff₀ d).mpr ?_,
    by positivity, ?_, ?_, ?_⟩
  · have a := le_of_sq_le_sq (a := -x) (b := r) (by nlinarith [sq_nonneg y]) hr
    linarith
  · have a := le_of_sq_le_sq (a := x) (b := r) (by nlinarith [sq_nonneg y]) hr
    linarith
  · field_simp
  · have v : (x/(r+y))^2*(r+y) = r-y := by
      rw [← k]
      field_simp
    linarith only [v]
  · change r = _
    have v : (x/(r+y))^2*(r+y) = r-y := by
      rw [← k]
      field_simp
    linarith only [v]

/-- Only the intersections of adjacent rational tangents need to be tested. -/
theorem polygon {x y l : ℝ} (h : 0 ≤ y)
    (cover : ∀ s : ℝ, -1 ≤ s → s ≤ 1 →
      ∃ a b : ℝ, a ≤ s ∧ s ≤ b ∧ 0 < 1+a*b ∧ (a+b)*x+(1-a*b)*y < (1+a*b)*l)
    {u v : ℝ} (huv : u^2+v^2 ≤ 1) : u*x+v*y < l := by
  obtain ⟨s,k,p,q,r,hx,hy,hr⟩ := direction h (x := x)
  obtain ⟨a,b,ha,hb,hp,hl⟩ := cover s p q
  refine (disk huv).trans_lt ?_
  apply lt_of_mul_lt_mul_left _ hp.le
  rw [hx,hy] at hl
  rw [hr]
  linarith only [hl,mul_nonneg r (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb))]

/-- Smoothness bounds both the interpolation loss and the relaxation
where either endpoint may satisfy a signed observation. -/
theorem chord {f : ℝ → ℝ} {B i j x : ℝ} (h : Smooth f B) (hb : 0 ≤ B)
    (hi : i < x) (hj : x < j) :
    (j-i)*f x ≤ (j-x)*f i+(x-i)*f j+(j-i)*B*(j-i)^2/8 := by
  obtain ⟨d,a,v,w,k⟩ := h
  have z := secant v w (fun t => (abs_le.mp (k t)).1) hi hj
  linarith only [z,mul_nonneg (mul_nonneg (sub_nonneg.mpr (hi.trans hj).le) hb)
    (sq_nonneg (2*x-i-j))]

theorem endpoint {f : ℝ → ℝ} {B i j x : ℝ} (h : Smooth f B) (hb : 0 ≤ B)
    (hi : i ≤ x) (hj : x ≤ j) :
    f x ≤ max (f i) (f j) + B*(j-i)^2/8 := by
  have p := le_max_left (f i) (f j)
  have q := le_max_right (f i) (f j)
  have u := mul_nonneg hb (sq_nonneg (j-i))
  rcases hi.eq_or_lt with s|s
  · subst i
    linarith
  rcases hj.eq_or_lt with t|t
  · subst j
    linarith
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (s.trans t))
  linarith only [chord h hb s t, mul_le_mul_of_nonneg_left p (sub_nonneg.mpr hj),
    mul_le_mul_of_nonneg_left q (sub_nonneg.mpr hi)]

/-- No choice of drift changes both opposing secant requirements. -/
theorem speed {p q d S v : ℝ} (hp : p ≤ d+S) (hq : q ≤ S-d) (hv : |v| ≤ S) :
    p+q ≤ 2*S ∧ |d+v| ≤ 2*S-min p q := by
  have k := abs_le.mp hv
  exact ⟨by linarith, abs_le.mpr ⟨by linarith [min_le_left p q],
    by linarith [min_le_right p q]⟩⟩

theorem velocity {x y u v a b E m n : ℝ} (ha : 0 < a) (hb : a ≤ b)
    (hm : m^2+n^2 ≤ 1) (he : a^2*x^2+b^2*y^2+u^2+v^2 ≤ E) :
    2*a*|m*(x*u-y*v)+n*(x*v+y*u)| ≤ E := by
  have h : 0 ≤ E-(a^2*(m*x+n*y)^2+a^2*(n*x-m*y)^2+u^2+v^2) := by
    linarith only [he, mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ ha.le hb 2)) (sq_nonneg y),
      mul_nonneg (mul_nonneg (sq_nonneg a) (sub_nonneg.mpr hm))
        (add_nonneg (sq_nonneg x) (sq_nonneg y))]
  rw [←abs_of_pos (show 0 < 2*a by positivity), ←abs_mul]
  rw [abs_le]
  constructor
  · linarith only [h,sq_nonneg (a*(m*x+n*y)+u),sq_nonneg (a*(n*x-m*y)+v)]
  · linarith only [h,sq_nonneg (a*(m*x+n*y)-u),sq_nonneg (a*(n*x-m*y)-v)]

theorem crossBound {x y a b E n : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hn : |n| ≤ 1) (he : a^2*x^2+b^2*y^2 ≤ E) :
    |n*x*y| ≤ E/(2*a*b) := by
  rw [le_div_iff₀ (by positivity), abs_mul,abs_mul]
  have u := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (abs_nonneg x))
      (abs_nonneg y)) (show 0 ≤ 2*a*b by positivity)
  have v := sq_nonneg (a*|x|-b*|y|)
  rw [sub_sq,mul_pow,mul_pow, sq_abs,sq_abs] at v
  linarith only [he,u,v]

/-- The high-frequency diagonal term cannot account for the chord on its own. -/
theorem product {f h : ℝ → ℝ} {i x j E M : ℝ}
    (hd : Smooth f E) (hc : ∀ t, |h t| ≤ M) (hi : i < x) (hj : x < j) :
    ((j-x)*(f x+h x-f i-h i)+(x-i)*(f x+h x-f j-h j))/(j-i) ≤
      E*(x-i)*(j-x)/2+2*M := by
  obtain ⟨d,a,v,w,k⟩ := hd
  have z := secant v w (fun t => (abs_le.mp (k t)).1) hi hj
  have u (t : ℝ) : h x-h t ≤ 2*M := by
    linarith only [(abs_le.mp (hc x)).2,(abs_le.mp (hc t)).1]
  rw [div_le_iff₀ (sub_pos.mpr (hi.trans hj))]
  linarith only [z,mul_le_mul_of_nonneg_left (u i) (sub_pos.mpr hj).le,
    mul_le_mul_of_nonneg_left (u j) (sub_pos.mpr hi).le]

theorem box {u v T r P : ℝ} (ht : 0 < T) (hu : 1/T ≤ u) (hr : 1 ≤ r)
    (h : r*u ≤ v) (k : u*v ≤ P) :
    r/T ≤ v ∧ v ≤ P*T ∧ r*u^2 ≤ P ∧ r ≤ P*T^2 := by
  have pu : 0 < u := lt_of_lt_of_le (by positivity) hu
  have pv : 0 < v := lt_of_lt_of_le (by positivity) h
  have low : r/T ≤ v := by
    rw [←mul_one_div]
    exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans h
  have upper : v ≤ P*T := by
    linarith only [k, mul_le_mul_of_nonneg_right ((div_le_iff₀ ht).mp hu) pv.le,
      mul_le_mul_of_nonneg_right k ht.le]
  refine ⟨low,upper,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right h pu.le,k]
  · linarith only [(div_le_iff₀ ht).mp (low.trans upper)]

/-- Absorb the error of the cross block into the two diagonal budgets. -/
theorem absorb {l c r e m n p q t : ℝ} (ht : 0 < t) (he : 0 ≤ e)
    (hm : |m| ≤ 1) (hn : |n| ≤ 1) (hc : |c| ≤ e*p*q) :
    m*(l-r)+2*n*c ≤ |l|+|r| + e*t*p^2 + e/t*q^2 := by
  have j : |m*(l-r)| ≤ |l|+|r| := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans (abs_sub _ _)
  have k : |n*c| ≤ e*p*q := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hn).trans hc
  have b : 2*e*p*q ≤ e*t*p^2+e/t*q^2 := by
    field_simp
    linarith only [mul_nonneg he (sq_nonneg (t*p-q))]
  linarith only [(le_abs_self _).trans j,(le_abs_self _).trans k,b]

/-- An error-controlled positive form contradicts every fit, including zero energy. -/
theorem separate {R E S Z : ℝ} (hR : 0 < R) (hE : 0 < E)
    (budget : S ≤ E) (bound : 0 < 2*R*S-E*Z ∨ Z = 0) : Z/2 < R := by
  rcases bound with h|h
  · apply lt_of_mul_lt_mul_left _ hE.le
    linarith only [h,mul_le_mul_of_nonneg_left budget hR.le]
  · linarith only [h,hR]

/-- Scaled second-harmonic magnitudes obey 2A=|m|P and 2B=|m|Q.
P and Q denote squared quadrature norms. The last variable C is the sum frequency. -/
theorem spectral {a b P Q A B C m n : ℝ} (h : m^2+n^2=1)
    (hp : 2*A=m*P) (hq : 2*B=m*Q) (hc : C^2=n^2*P*Q) :
    4*((a*A+b*B)^2+a*b*C^2) ≤ (a*P+b*Q)^2 ∧
    4*A*B*(a*P+b*Q)^2 = 4*(a*A+b*B)^2*(4*A*B+C^2) := by
  obtain rfl : A=m*P/2 := by linarith
  obtain rfl : B=m*Q/2 := by linarith
  rw [hc]
  constructor
  · linarith only [sq_nonneg (n*(a*P-b*Q)),
      congrArg (fun x => x*(a*P+b*Q)^2) h]
  · have z := congrArg (fun x => x*(m^2*P*Q*(a*P+b*Q)^2)) h
    linarith only [z]

theorem tangent (s : ℝ) :
    (2*s/(1+s^2))^2+((1-s^2)/(1+s^2))^2=1 := by
  have k : 0 < 1+s^2 := by positivity
  field_simp
  ring

end MixingLaw
