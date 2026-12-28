module

public import PhysicsCAS.Reciprocity
public import Mathlib.Analysis.Complex.Norm

/-! Harmonic tests for two quadratic readouts of the same two normal modes.
Algebraic identities hold for complex Fourier coefficients as well.
The physical frequencies and the extraction of phasors are external. -/

@[expose] public section
noncomputable section
namespace AlignmentLaw

section Algebra
variable {R : Type} [CommRing R]

/-- The columns are ordered as slow double, fast double, sum, in each detector. -/
def defect (a b c u v w : R) := a*c*v - 2*a*b*w + b*c*u

/-- A traceless response in one detector and an arbitrary commuting response in the other. -/
theorem aligned (p q h k t g : R) :
    defect (h*p^2) (-h*q^2) (2*k*p*q)
      ((t+g*h)*p^2) ((t-g*h)*q^2) (2*g*k*p*q) = 0 := by
  unfold defect
  ring

/-- In the normal basis, h and k are the entries of the first traceless form,
s and w are the corresponding entries of the traceless part of the second form. -/
theorem diagnose (p q h k t s w : R) :
    defect (h*p^2) (-h*q^2) (2*k*p*q)
      ((t+s)*p^2) ((t-s)*q^2) (2*w*p*q) =
      4*h*(h*w-k*s)*p^3*q^3 := by
  unfold defect
  ring

theorem commutator (h k t s w : R) :
    (h*w+k*(t-s)) - ((t+s)*k-w*h) = 2*(h*w-k*s) := by ring

theorem rotate (x y i j t v d : R) :
    (t+d)*(i*x-j*y)^2+2*v*(i*x-j*y)*(j*x+i*y)+(t-d)*(j*x+i*y)^2 =
      t*(i^2+j^2)*(x^2+y^2)+(d*(i^2-j^2)+v*(2*i*j))*(x^2-y^2)+
      2*(v*(i^2-j^2)-d*(2*i*j))*x*y := by ring

theorem orthogonal {i j : R} (h : i^2+j^2=1) :
    (2*i*j)^2+(i^2-j^2)^2=1 := by
  rw [show (2*i*j)^2+(i^2-j^2)^2 = (i^2+j^2)^2 by ring, h]
  ring

/-- d is half the difference of diagonal entries of the force in geometric axes. -/
theorem geometry (p q e t v d : R) {m n : R} (h : m^2+n^2=1) :
    defect (e*m*p^2) (-(e*m)*q^2) (2*(e*n)*p*q)
      ((t+(d*n+v*m))*p^2) ((t-(d*n+v*m))*q^2) (2*(v*n-d*m)*p*q) =
      -4*e^2*m*d*p^3*q^3 := by
  rw [diagnose]
  rw [show e*m*(v*n-d*m)-e*n*(d*n+v*m) = -e*d*(m^2+n^2) by ring,h]
  ring

theorem spectator (a b u v x y : R) :
    2*((a*x+b*y)*(u*x+v*y)) =
      (a*u+b*v)*(x^2+y^2)+(a*u-b*v)*(x^2-y^2)+2*(a*v+b*u)*x*y := by ring

/-- At 3:1 the difference line overlaps the slow double. It contributes
extra clock amplitude z and force amplitude g*z. -/
theorem collision {a b c u v w : R} (g z : R)
    (f : defect a b c u v w = 0) (hw : w=g*c) :
    defect (a+z) b c (u+g*z) v w = z*(c*v-b*w) := by
  rw [hw] at f ⊢
  calc
    _ = defect a b c u v (g*c) + z*(c*v-b*(g*c)) := by unfold defect; ring
    _ = _ := by rw [f,zero_add]

/-- P,Q denote conjugates of p,q. No division by a spectral line is used. -/
theorem phase (q P Q h k : R) :
    (-h*Q^2)*(2*k*P*q)^2 = (-h*q^2)*(2*k*P*Q)^2 := by ring

theorem resonance {a b c u v w B C z : R} (g : R)
    (f : defect a b c u v w = 0) (hw : w=g*c)
    (hz : B*z^2=b*C^2) :
    B*(defect (a+z) b c (u+g*z) v w)^2 =
      b*C^2*(c*v-b*w)^2 := by
  rw [collision g z f hw,mul_pow,← mul_assoc,hz]

theorem transfer {a b c u v w : R} (h : defect a b c u v w = 0) :
    (2*a*b)*w = c*(a*v+b*u) := by
  calc
    _ = c*(a*v+b*u) - defect a b c u v w := by unfold defect; ring
    _ = _ := by rw [h, sub_zero]

end Algebra

open scoped ComplexConjugate

/-- A disk in the complex plane. Its radius bounds the modulus of the error. -/
def Near (z a : ℂ) (r : ℝ) := ‖z-a‖ ≤ r

section Disks
variable {x y a b c : ℂ} {r s t u v : ℝ}

theorem point (x : ℂ) : Near x x 0 := by simp [Near]

theorem merge (hx : Near x a r) (hy : Near y b s) (hc : a+b=c) (ht : r+s=t) :
    Near (x+y) c t := by
  unfold Near at *
  rw [← ht, ← hc, show x+y-(a+b)=x-a+(y-b) by ring]
  exact (norm_add_le _ _).trans (add_le_add hx hy)

theorem subtract (hx : Near x a r) (hy : Near y b s) (hc : a-b=c) (ht : r+s=t) :
    Near (x-y) c t := by
  unfold Near at *
  rw [← ht, ← hc, show x-y-(a-b)=x-a-(y-b) by ring]
  exact (norm_sub_le _ _).trans (add_le_add hx hy)

theorem reflect (hx : Near x a r) (hc : conj a=c) :
    Near (conj x) c r := by
  unfold Near at *
  rw [← hc, ← map_sub, Complex.norm_conj]
  exact hx

theorem ceiling (h : 0 ≤ u) (q : a.re^2+a.im^2≤u^2) : ‖a‖ ≤ u := by
  nlinarith only [h,q,Complex.sq_norm_sub_sq_re a]

theorem multiply (hx : Near x a r) (hy : Near y b s)
    (hu : ‖a‖ ≤ u) (hv : ‖b‖ ≤ v) (hc : a*b=c)
    (ht : r*v+s*u+r*s=t) : Near (x*y) c t := by
  unfold Near at *
  have hr := (norm_nonneg _).trans hx
  have hs := (norm_nonneg _).trans hy
  rw [← hc, ← ht,show x*y-a*b=(x-a)*b+(y-b)*a+(x-a)*(y-b) by ring]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
  · rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul hx hv (norm_nonneg _) hr)
      (mul_le_mul hy hu (norm_nonneg _) hs)
  · rw [norm_mul]
    exact mul_le_mul hx hy (norm_nonneg _) hr

theorem away (h : Near x a r) (q : r^2 < a.re^2+a.im^2) : x ≠ 0 := by
  intro e
  unfold Near at h
  rw [e, zero_sub, norm_neg] at h
  linarith only [Complex.sq_norm_sub_sq_re a, q, pow_le_pow_left₀ (norm_nonneg _) h 2]

end Disks

/-- A nonzero product tests the imbalance of the two geometric diagonals.
All hypotheses on amplitudes and mixing are essential. -/
theorem sensitive {e m d p q : ℂ} (he : e≠0) (hm : m≠0) (hp : p≠0) (hq : q≠0) :
    -4*e^2*m*d*p^3*q^3=0 ↔ d=0 := by
  simp [he, hm, hp, hq]

theorem mixing (a b i j : ℝ) :
    (a*(i^2)+b*(j^2))-(a*(j^2)+b*(i^2)) = (a-b)*(i^2-j^2) ∧
      2*(a*i*j-b*i*j) = (a-b)*(2*i*j) := by constructor <;> ring

theorem gap {a b i j : ℝ} (h : i^2+j^2=1) :
    ((a*i^2+b*j^2)-(a*j^2+b*i^2))^2 + 4*(a*i*j-b*i*j)^2 = (b-a)^2 := by
  rw [show ((a*i^2+b*j^2)-(a*j^2+b*i^2))^2+4*(a*i*j-b*i*j)^2 =
      (b-a)^2*(i^2+j^2)^2 by ring,h]
  ring

/-- Changing axes in a spectator replaces each of its two charge vectors by
the same signed vector. Only correlations across opposite signs survive. -/
theorem correlation (x y z a b c i j k : ℝ)
    (hi : i^2=1) (hj : j^2=1) (hk : k^2=1) :
    (x+y+z)*(a+b+c)-(i*x+j*y+k*z)*(i*a+j*b+k*c) =
    (1-i*j)*(x*b+y*a)+(1-i*k)*(x*c+z*a)+(1-j*k)*(y*c+z*b) := by
  linear_combination -x*a*hi - y*b*hj - z*c*hk

theorem neighbours {a b c d p q : ℤ}
    (h : b*c-a*d=1) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hl : a*q < b*p) (hu : d*p < c*q) :
    b+d ≤ q := by
  have h1 : 1 ≤ b*p-a*q := by omega
  have h2 : 1 ≤ c*q-d*p := by omega
  calc
    b+d ≤ b*(c*q-d*p) + d*(b*p-a*q) := by
      simpa using add_le_add (mul_le_mul_of_nonneg_left h2 hb) (mul_le_mul_of_nonneg_left h1 hd)
    _ = (b*c-a*d)*q := by ring
    _ = q := by rw [h,one_mul]

theorem lattice (x : ℤ) (h : x ≠ 0) : (1:ℝ) ≤ |(x:ℝ)| := by
  have g : (1:ℤ) ≤ |x| := by
    rcases le_total 0 x with hl|hl
    · rw [abs_of_nonneg hl]
      omega
    · rw [abs_of_nonpos hl]
      omega
  exact_mod_cast g

/-- Two sources give a uniform lower bound even with arbitrarily many slots. -/
theorem two {a b r s x y g t : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hx : a ≤ |x|) (hy : b ≤ |y|)
    (hg : g ≤ |r-s|) (ht : (a+b)*t ≤ a*b*g)
    (i j : ℤ) (h : i ≠ 0 ∨ j ≠ 0) :
    min t (max a b) ≤ max |x*((i:ℝ)+r*j)| |y*((i:ℝ)+s*j)| := by
  rw [abs_mul,abs_mul]
  by_cases hz : j=0
  · have hi := lattice i (h.resolve_right (not_not.mpr hz))
    simp only [hz,Int.cast_zero,mul_zero,add_zero]
    exact (min_le_right _ _).trans (max_le_max
      (hx.trans (le_mul_of_one_le_right (abs_nonneg _) hi))
      (hy.trans (le_mul_of_one_le_right (abs_nonneg _) hi)))
  have hj := lattice j hz
  have hg' : g ≤ |(i:ℝ)+r*j|+|(i:ℝ)+s*j| := by
    calc
      g ≤ |r-s| * |(j:ℝ)| := hg.trans (le_mul_of_one_le_right (abs_nonneg _) hj)
      _ = |((i:ℝ)+r*j)-((i:ℝ)+s*j)| := by rw [← abs_mul]; congr 1; ring
      _ ≤ _ := abs_sub _ _
  apply (min_le_left _ _).trans
  apply le_of_mul_le_mul_left _ (add_pos ha hb)
  have h1 := mul_le_mul_of_nonneg_right hx (abs_nonneg ((i:ℝ)+r*j))
  have h2 := mul_le_mul_of_nonneg_right hy (abs_nonneg ((i:ℝ)+s*j))
  exact ht.trans ((mul_le_mul_of_nonneg_left hg' (mul_pos ha hb).le).trans (by
    rw [add_mul]
    have h3 := mul_le_mul_of_nonneg_left (h1.trans (le_max_left _
      (|y| * |(i:ℝ)+s*j|))) hb.le
    have h4 := mul_le_mul_of_nonneg_left (h2.trans (le_max_right
      (|x| * |(i:ℝ)+r*j|) _)) ha.le
    linarith only [h3,h4]))

/-- Prediction of a held-out coefficient without an inversion at a possibly zero line. -/
theorem forecast {x y a b p z : ℂ} {r s m u t : ℝ}
    (hx : Near x a r) (hy : Near y b s) (eq : x*z=y) (center : a*p=b)
    (hm : m^2 ≤ a.re^2+a.im^2) (hr : r<m)
    (hu : ‖p‖ ≤ u) (ht : s+r*u ≤ (m-r)*t) : Near z p t := by
  unfold Near at *
  have hl : m ≤ ‖a‖ := by nlinarith only [norm_nonneg a,hm,Complex.sq_norm_sub_sq_re a]
  have h : m-r ≤ ‖x‖ := by
    have H := norm_sub_le x (x-a)
    rw [show x-(x-a)=a by ring] at H
    linarith only [hl,H,hx]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hr)
  apply (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans
  rw [← norm_mul, show x*(z-p)=(y-b)-(x-a)*p by rw [← eq,← center]; ring]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  exact (add_le_add hy (mul_le_mul hx hu (norm_nonneg _) ((norm_nonneg _).trans hx))).trans ht

theorem phaseLock (a b : ℝ) (p : ℂ) :
    ((a*p)*conj (b*p)).im = 0 := by
  simp [Complex.mul_im, Complex.mul_re]
  ring

theorem negative {u : ℝ} (hu : u ≤ 0) (p : ℂ) :
    ((u*p)*conj p).re ≤ 0 ∧ ((u*p)*conj p).im = 0 := by
  simp [Complex.mul_im, Complex.mul_re]
  constructor
  · nlinarith only [mul_nonpos_of_nonpos_of_nonneg hu (sq_nonneg p.re),
      mul_nonpos_of_nonpos_of_nonneg hu (sq_nonneg p.im)]
  · ring

theorem direction (h k : ℝ) (p q : ℂ) :
    let u := (2*k*p*q)^2*conj (h*p^2*(-h*q^2))
    u.re ≤ 0 ∧ u.im = 0 := by
  have e : (2*k*p*q)^2*conj (h*p^2*(-h*q^2)) =
      (((-4*k^2*h^2:ℝ):ℂ)*(p*q)^2)*conj ((p*q)^2) := by
    push_cast
    simp only [map_mul,map_neg,map_pow,Complex.conj_ofReal]
    ring
  dsimp
  rw [e]
  exact negative (by nlinarith only [mul_nonneg (sq_nonneg k) (sq_nonneg h)]) _

theorem nonreal {x a : ℂ} {r : ℝ} (h : Near x a r) (bad : r < |a.im|) :
    x.im ≠ 0 := by
  intro e
  have u := (Complex.abs_im_le_norm (x-a)).trans h
  rw [Complex.sub_im,e,zero_sub,abs_neg] at u
  exact bad.not_ge u

theorem wrongSign {x a : ℂ} {r : ℝ} (h : Near x a r) (bad : r < a.re) :
    0 < x.re := by
  have u := (Complex.abs_re_le_norm (x-a)).trans h
  rw [Complex.sub_re] at u
  linarith only [bad,(abs_le.mp u).1]

/-- Every point in an open subset of five real observables is attained.
The remaining observable is fixed by the cubic, unless an independent
quadratic response is present. -/
theorem sectionFive (a b c u v : ℝ) (ha : 0<a) (hb : b<0) :
    ∃ p q k t g : ℝ, p ≠ 0 ∧ q ≠ 0 ∧ a=p^2 ∧ b= -q^2 ∧
      c=2*k*p*q ∧ u=(t+g)*p^2 ∧ v=(t-g)*q^2 := by
  have hp := ne_of_gt (Real.sqrt_pos.2 ha)
  have hq := ne_of_gt (Real.sqrt_pos.2 (neg_pos.mpr hb))
  have hb0 := hb.ne
  refine ⟨Real.sqrt a,Real.sqrt (-b),c/(2*Real.sqrt a*Real.sqrt (-b)),
    (u/a-v/b)/2,(u/a+v/b)/2,hp,hq,?_,?_,?_,?_,?_⟩
  · rw [Real.sq_sqrt ha.le]
  · rw [Real.sq_sqrt (neg_pos.mpr hb).le,neg_neg]
  · field_simp
  · rw [Real.sq_sqrt ha.le]
    field_simp
    ring
  · rw [Real.sq_sqrt (neg_pos.mpr hb).le]
    field_simp
    ring

theorem sectionSix (a b c u v w : ℝ) (ha : 0<a) (hb : b<0) :
    ∃ p q k t g z : ℝ, a=p^2 ∧ b= -q^2 ∧ c=2*k*p*q ∧ u=(t+g)*p^2 ∧
      v=(t-g)*q^2 ∧ w=2*(g*k+z)*p*q := by
  obtain ⟨p,q,k,t,g,hp,hq,f₁,f₂,f₃,f₄,f₅⟩ := sectionFive a b c u v ha hb
  refine ⟨p,q,k,t,g,w/(2*p*q)-g*k,f₁,f₂,f₃,f₄,f₅,?_⟩
  rw [add_sub_cancel]
  field_simp

end AlignmentLaw
