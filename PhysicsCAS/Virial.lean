module

public import PhysicsCAS.Evolve
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.Mul

/-! Clock and force contrasts from an energy cap. -/
@[expose] public section
noncomputable section
namespace VirialLaw
open Set Real
set_option maxHeartbeats 1800000

/-- The quadratic virial identity with arbitrary symmetric mixing. -/
theorem quadratic {x y v w f g : ℝ → ℝ} {t : ℝ}
    (dx : HasDerivAt x (v t) t) (dy : HasDerivAt y (w t) t)
    (dv : HasDerivAt v (-f t) t) (dw : HasDerivAt w (-g t) t) :
    HasDerivAt (fun u => x u^2+y u^2) (2*(x t*v t+y t*w t)) t ∧
    HasDerivAt (fun u => 2*(x u*v u+y u*w u))
      (2*(v t^2+w t^2-(x t*f t+y t*g t))) t := by
  constructor
  · convert (dx.pow 2).add (dy.pow 2) using 1
    ring
  · convert ((dx.mul dv).add (dy.mul dw)).const_mul 2 using 1
    ring

/-- Schur complement barrier in one coordinate. -/
theorem schur (a b c x y : ℝ) (hc : 0<c) :
    (a-b^2/c)*x^2 ≤ a*x^2+2*b*x*y+c*y^2 := by
  field_simp
  nlinarith [sq_nonneg (b*x+c*y)]

theorem noExit {f : ℝ → ℝ} {T R : ℝ} (ht : 0 ≤ T)
    (hf : ContinuousOn f (Icc 0 T)) (h : f 0<R)
    (wall : ∀ t ∈ Icc 0 T, f t ≠ R) : f T<R := by
  by_contra! he
  obtain ⟨u,hu,eq⟩ := intermediate_value_Icc ht hf ⟨h.le,he⟩
  exact wall u hu eq

theorem barrier {level defect V E : ℝ}
    (h : E+defect<level) (hV : level-2*V ≤ defect) : E < 2*V := by linarith

/-- Secants for the only negative power occurring in a normalized strip. -/
theorem reciprocal {a b t : ℝ} (ha : 0<a) (hb : 0<b) (ht : t ∈ Icc (0:ℝ) 1) :
    1/((1-t)*a+t*b) ≤ (1-t)/a+t/b := by
  have hp : 0 < (1-t)*a+t*b := by
    rcases ht.1.eq_or_lt with e|p
    · simp [← e,ha]
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) ha.le) (mul_pos p hb)
  have h := mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) (sq_nonneg (b-a))
  field_simp
  linarith

theorem positivePower {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : t ∈ Icc (0:ℝ) 1) (n : ℕ) :
    ((1-t)*a+t*b)^n ≤ (1-t)*a^n+t*b^n := by
  simpa only [smul_eq_mul] using
    (convexOn_pow (𝕜:=ℝ) n).2 ha hb (sub_nonneg.mpr ht.2) ht.1 (by ring)

/-- Scalar remainder for x · ∇V - 2V. -/
theorem defect {P : ℝ} (hp : 0<P) (x : ℝ) :
    |x*(P*sin (x/P))-2*P^2*(1-cos (x/P))| ≤ x^4/(6*P^2) := by
  have hx : |P*sin (x/P)| ≤ |x| := by
    rw [abs_mul,abs_of_pos hp]
    refine (mul_le_mul_of_nonneg_left abs_sin_le_abs hp.le).trans ?_
    rw [abs_div,abs_of_pos hp]
    exact le_of_eq (by field_simp)
  have h : x*(P*sin (x/P)) ≤ x^2 := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    apply (mul_le_mul_of_nonneg_left hx (abs_nonneg x)).trans
    rw [← sq,sq_abs]
  have l := mul_le_mul_of_nonneg_left (EvolveLaw.residual hp x) (abs_nonneg x)
  rw [← abs_mul,← mul_div_assoc,← pow_succ',show |x|^4=x^4 from Even.pow_abs (show Even 4 from ⟨2, rfl⟩) x] at l
  obtain ⟨a,b⟩ := EvolveLaw.potential hp x
  have hq : 0 ≤ x^4/(12*P^2) := by positivity
  rw [abs_le] at l ⊢
  have he : x^4/(6*P^2) = 2*(x^4/(12*P^2)) := by field_simp; ring
  constructor <;> linarith

theorem modeForce (x : ℝ) : sin x^2 ≤ 2*(1-cos x) := by
  nlinarith [sin_sq_add_cos_sq x,sq_nonneg (1-cos x)]

theorem gradient {P : ℝ} (hp : 0<P) (x y : ℝ) :
    |P/2*sin (2*x/P)*cos (2*y/P)-x| ≤
      2*|x| *(|x|^2+3*|y|^2)/(3*P^2) := by
  have e := EvolveLaw.gradient hp (2*x) (2*y)
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at e
  rw [show P/2*sin (2*x/P)*cos (2*y/P)-x =
    (P*sin (2*x/P)*cos (2*y/P)-2*x)/2 by ring, abs_div,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  field_simp at e ⊢
  linarith

/-- A tilted pair of sinusoids, evaluated on x+y and x-y. -/
def sqSignal (P r : ℝ) := (P*sin (r/P))^2/2

theorem first {r : ℝ → ℝ} {t P v : ℝ} (hp : 0<P) (h : HasDerivAt r v t) :
    HasDerivAt (fun u => sqSignal P (r u)) (P/2*sin (2*r t/P)*v) t := by
  unfold sqSignal
  convert ((((h.div_const P).sin.const_mul P).pow 2).div_const 2) using 1
  rw [mul_div_assoc,Real.sin_two_mul]
  field_simp
  ring

theorem second {r v : ℝ → ℝ} {t P a : ℝ} (hp : 0<P)
    (h : HasDerivAt r (v t) t) (hv : HasDerivAt v a t) :
    HasDerivAt (fun u => P/2*sin (2*r u/P)*v u)
      (cos (2*r t/P)*v t^2+P/2*sin (2*r t/P)*a) t := by
  convert (((((h.const_mul 2).div_const P).sin).const_mul (P/2)).mul hv) using 1
  field_simp

theorem norm (P x y : ℝ) :
    sqSignal P (x+y)+sqSignal P (x-y) =
      (P*sin (x/P)*cos (y/P))^2+(P*cos (x/P)*sin (y/P))^2 := by
  unfold sqSignal
  rw [add_div,sub_div,sin_add,sin_sub]
  ring

theorem acceleration (P x y f g : ℝ) :
    P/2*sin (2*(x+y)/P)*(f+g)+P/2*sin (2*(x-y)/P)*(f-g) =
    2*((P/2*sin (2*x/P)*cos (2*y/P))*f+(P/2*sin (2*y/P)*cos (2*x/P))*g) := by
  rw [mul_add 2 x,mul_sub 2 x,add_div,sub_div,sin_add,sin_sub]
  ring

theorem speed (a b v w : ℝ) :
    |cos a*(v+w)^2+cos b*(v-w)^2| ≤ 2*(v^2+w^2) := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (v+w)), abs_of_nonneg (sq_nonneg (v-w))]
  nlinarith [mul_le_mul_of_nonneg_right (abs_cos_le_one a) (sq_nonneg (v+w)),
    mul_le_mul_of_nonneg_right (abs_cos_le_one b) (sq_nonneg (v-w))]

theorem curvature {a b x y f g V K T E R U W : ℝ} (energy : K+2*V ≤ E)
    (pos : 0 ≤ V) (speed : |T| ≤ 2*K) (h : |x*f+y*g-2*V| ≤ R)
    (p : |(a-x)*f| ≤ U) (q : |(b-y)*g| ≤ W) :
    |T-2*(a*f+b*g)| ≤ 2*(E+R+U+W) := by
  rw [abs_le] at speed h p q ⊢
  constructor <;> linarith

theorem clockHessian (x y v w : ℝ) :
    |-sin x*sin y*(v^2+w^2)+2*cos x*cos y*v*w| ≤ v^2+w^2 := by
  have e : -sin x*sin y*(v^2+w^2)+2*cos x*cos y*v*w =
      (cos (x+y)*(v+w)^2-cos (x-y)*(v-w)^2)/2 := by
    rw [cos_add,cos_sub]
    ring
  rw [e,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply div_le_iff₀ (by norm_num : (0:ℝ)<2) |>.mpr
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (v+w)), abs_of_nonneg (sq_nonneg (v-w))]
  nlinarith [mul_le_mul_of_nonneg_right (abs_cos_le_one (x+y)) (sq_nonneg (v+w)),
    mul_le_mul_of_nonneg_right (abs_cos_le_one (x-y)) (sq_nonneg (v-w))]

theorem cross {P : ℝ} (h : 0<P) (x y : ℝ) :
    |P*sin (x/P)*P*sin (y/P)*(cos (x/P)*cos (y/P)-1)| ≤
      |x| * |y| * (x^2+y^2)/(2*P^2) := by
  have hs (z : ℝ) : |P*sin (z/P)| ≤ |z| := by
    rw [abs_mul,abs_of_pos h]
    apply (mul_le_mul_of_nonneg_left abs_sin_le_abs h.le).trans
    rw [abs_div,abs_of_pos h]
    exact le_of_eq (by field_simp)
  have hc (t : ℝ) : |cos t-1| ≤ t^2/2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (cos_le_one _))]
    linarith [one_sub_sq_div_two_le_cos (x:=t)]
  have hj (a b : ℝ) : |cos a*cos b-1| ≤ (a^2+b^2)/2 := by
    rw [show cos a*cos b-1=(cos a-1)*cos b+(cos b-1) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    have e := mul_le_mul (hc a) (abs_cos_le_one b) (abs_nonneg _) (by positivity)
    linarith [hc b]
  rw [mul_assoc (P*sin _) P _,abs_mul,abs_mul (P*sin _)]
  apply (mul_le_mul (mul_le_mul (hs x) (hs y) (abs_nonneg _) (abs_nonneg _))
    (hj _ _) (abs_nonneg _) (by positivity)).trans
  exact le_of_eq (by field_simp)

theorem modeSquare (P t v a : ℝ) :
    2*t*(P*v*sin a) ≤ t^2*v^2+2*P^2*(1-cos a) := by
  nlinarith [sq_nonneg (t*v-P*sin a),mul_le_mul_of_nonneg_left (modeForce a) (sq_nonneg P)]

theorem force {F K E : ℝ} (h : 0<K) (bound : ∀ t : ℝ, 2*t*F ≤ t^2*K+E) :
    F^2 ≤ K*E := by
  have b := bound (F/K)
  field_simp at b
  linarith

theorem convex {f g h : ℝ → ℝ} {M L H : ℝ}
    (df : ∀ t, HasDerivAt f (g t) t)
    (dg : ∀ t, HasDerivAt g (h t) t)
    (bound : ∀ t ∈ Icc L H, -2*M ≤ h t) :
    ConvexOn ℝ (Icc L H) (fun t => M*t^2+f t) := by
  have d (t) : HasDerivAt (fun u => M*u^2+f u) (2*M*t+g t) t := by
    convert (((hasDerivAt_id' t).pow 2).const_mul M).add (df t) using 1
    ring
  have e (t) : HasDerivAt (fun u => 2*M*u+g u) (2*M+h t) t := by
    simpa only [mul_one,Pi.add_def] using ((hasDerivAt_id' t).const_mul (2*M)).add (dg t)
  exact convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc L H)
    (fun t _ => (d t).continuousAt.continuousWithinAt)
    (fun t _ => (d t).hasDerivWithinAt) (fun t _ => (e t).hasDerivWithinAt)
    (fun t ht => by linarith [bound t (interior_subset ht)])

/-- Pointwise chord between the centroids of the two outer exposures. -/
theorem secant {f : ℝ → ℝ} {a b x y t L H : ℝ}
    (cv : ConvexOn ℝ (Icc L H) f)
    (ha : a ∈ Icc L H) (hb : b ∈ Icc L H)
    (hab : a<b) (ht : t ∈ Icc a b) (hx : f a ≤ x) (hy : f b ≤ y) :
    (b-a)*f t ≤ (b-t)*x+(t-a)*y := by
  have p := sub_pos.mpr hab
  have hl : 0 ≤ (b-t)/(b-a) := div_nonneg (sub_nonneg.mpr ht.2) p.le
  have hr : 0 ≤ (t-a)/(b-a) := div_nonneg (sub_nonneg.mpr ht.1) p.le
  have eq : (b-t)/(b-a)+(t-a)/(b-a) = 1 := by field_simp; ring
  have e := cv.2 ha hb hl hr eq
  simp only [smul_eq_mul] at e
  rw [show (b-t)/(b-a)*a+(t-a)/(b-a)*b=t by field_simp; ring] at e
  have u := e.trans (add_le_add (mul_le_mul_of_nonneg_left hx hl)
    (mul_le_mul_of_nonneg_left hy hr))
  field_simp at u
  linarith

theorem endpoint {ι : Type} (I : Finset ι) (w t : ι → ℝ)
    {f : ℝ → ℝ} {L H : ℝ} (cv : ConvexOn ℝ (Icc L H) f)
    (hw : ∀ i ∈ I, 0 ≤ w i) (mass : ∑ i ∈ I,w i=1)
    (ht : ∀ i ∈ I,t i ∈ Icc L H) :
    f (∑ i ∈ I,w i*t i) ≤ ∑ i ∈ I,w i*f (t i) := by
  simpa only [smul_eq_mul] using cv.map_sum_le hw mass ht

theorem middle {ι : Type} (I : Finset ι) (w t : ι → ℝ)
    {f : ℝ → ℝ} {a b x y L H : ℝ} (cv : ConvexOn ℝ (Icc L H) f)
    (ha : a ∈ Icc L H) (hb : b ∈ Icc L H) (hab : a<b)
    (hx : f a ≤ x) (hy : f b ≤ y)
    (hw : ∀ i ∈ I, 0 ≤ w i) (mass : ∑ i ∈ I,w i=1)
    (ht : ∀ i ∈ I,t i ∈ Icc a b) :
    (b-a)*(∑ i ∈ I,w i*f (t i)) ≤
      (b-(∑ i ∈ I,w i*t i))*x+((∑ i ∈ I,w i*t i)-a)*y := by
  have h : ∀ i ∈ I, (b-a)*(w i*f (t i)) ≤
      (b*w i-w i*t i)*x+(w i*t i-a*w i)*y := by
    intro i hi
    linarith only [mul_le_mul_of_nonneg_left (secant cv ha hb hab (ht i hi) hx hy) (hw i hi)]
  have e := Finset.sum_le_sum h
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      mass,mul_one,mul_one] at e
  exact e

theorem variance {ι : Type} (I : Finset ι) (w t : ι → ℝ)
    {L H : ℝ} (hw : ∀ i ∈ I, 0 ≤ w i) (mass : ∑ i ∈ I,w i=1)
    (ht : ∀ i ∈ I,t i ∈ Icc L H) :
    (∑ i ∈ I,w i*t i)^2 ≤ (∑ i ∈ I,w i*(t i)^2) ∧
    (∑ i ∈ I,w i*(t i)^2) ≤ (L+H)*(∑ i ∈ I,w i*t i)-L*H := by
  constructor
  · simpa only [smul_eq_mul] using
      (Even.convexOn_pow (𝕜:=ℝ) (n:=2) ⟨1,rfl⟩).map_sum_le hw mass
        (p:=t) (fun _ _ => mem_univ _)
  have h : ∀ i ∈ I,w i*(t i)^2 ≤ (L+H)*(w i*t i)-L*H*w i := by
    intro i hi
    have h1 := ht i hi
    linarith only [mul_nonneg (hw i hi) (mul_nonneg (sub_nonneg.mpr h1.1) (sub_nonneg.mpr h1.2))]
  have e := Finset.sum_le_sum h
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,mass,mul_one] at e
  exact e

theorem spread {a b t L H A B T : ℝ}
    (ht : t ∈ Icc a b) (hA : A ≤ (L+H)*a-L*H)
    (hB : B ≤ (L+H)*b-L*H) (hT : t^2 ≤ T) :
    (b-t)*A+(t-a)*B-(b-a)*T ≤ (b-a)*((t-L)*(H-t)) := by
  linarith only [mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left hB (sub_nonneg.mpr ht.1),
    mul_le_mul_of_nonneg_left hT (sub_nonneg.mpr (ht.1.trans ht.2))]

/-- Apply the convex bound to M u² ± f(u) and eliminate the second moments. -/
theorem contrast {a b t L H A B T M x y z : ℝ} (hab : a<b) (h : 0 ≤ M)
    (s : (b-t)*A+(t-a)*B-(b-a)*T ≤ (b-a)*((t-L)*(H-t)))
    (hp : (b-a)*(M*T+y) ≤ (b-t)*(M*A+x)+(t-a)*(M*B+z))
    (hn : (b-a)*(M*T-y) ≤ (b-t)*(M*A-x)+(t-a)*(M*B-z)) :
    |y-((b-t)*x+(t-a)*z)/(b-a)| ≤ M*((t-L)*(H-t)) := by
  rw [sub_div' (sub_pos.mpr hab).ne',abs_div,abs_of_pos (sub_pos.mpr hab),
      div_le_iff₀ (sub_pos.mpr hab),abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left s h]

theorem affine (a b t r s : ℝ) :
    (b-a)*(r+s*t)=(b-t)*(r+s*a)+(t-a)*(r+s*b) := by ring

theorem weight {a b t l h m n r q : ℝ}
    (x : a ∈ Icc l h) (y : t ∈ Icc m n) (z : b ∈ Icc r q)
    (u : h<m) (v : n<r) :
    (m-h)/(q-h) ≤ (t-a)/(b-a) ∧ (t-a)/(b-a) ≤ (n-l)/(r-l) := by
  obtain ⟨xl,xh⟩ := x
  obtain ⟨ym,yn⟩ := y
  obtain ⟨zr,zq⟩ := z
  rw [div_le_div_iff₀ (by linarith : 0<q-h) (by linarith : 0<b-a),
      div_le_div_iff₀ (by linarith : 0<b-a) (by linarith : 0<r-l)]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr xh) (show 0 ≤ q-m by linarith),
      mul_nonneg (sub_nonneg.mpr ym) (show 0 ≤ q-h by linarith),
      mul_nonneg (sub_nonneg.mpr zq) (sub_nonneg.mpr u.le)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr xl) (sub_nonneg.mpr v.le),
      mul_nonneg (sub_nonneg.mpr yn) (show 0 ≤ r-l by linarith),
      mul_nonneg (sub_nonneg.mpr zr) (show 0 ≤ n-l by linarith)]

/-- Sign the force by sign(Delta) and the clock by the measured turn. -/
theorem transfer {s d n p z M P G B R : ℝ}
    (hr : 0<R) (hd : 0 ≤ d) (hs : |s| ≤ B)
    (hn : |n| ≤ M) (hc : G ≤ z) (he : |p-z| ≤ P) :
    d*(2*(G-P)-B*M)/R ≤ d*(s*n+2*p)/R := by
  have h := mul_le_mul hs hn (abs_nonneg _) ((abs_nonneg _).trans hs)
  rw [← abs_mul] at h
  apply div_le_div_of_nonneg_right _ hr.le
  apply mul_le_mul_of_nonneg_left _ hd
  rw [abs_le] at he h
  linarith

/-- Both charge magnitudes grow with the same absolute coupling. -/
theorem envelope {d D s S t : ℝ} (x m : ℝ)
    (hm : 0 ≤ m) (hd : d ≤ D) (hs : s ≤ S) (ht : t ∈ Icc (0:ℝ) 1) :
    (1-t)*(d*(x-s*m))+t*(D*(x-S*m)) ≤
    ((1-t)*d+t*D)*(x-((1-t)*s+t*S)*m) := by
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) hm)
    (mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hs))]

theorem cosine (x y : ℝ) : 1-(x^2+y^2)/2 ≤ cos x*cos y := by
  linarith [one_sub_sq_div_two_le_cos (x:=x),one_sub_sq_div_two_le_cos (x:=y),
    mul_nonneg (sub_nonneg.mpr (cos_le_one x)) (sub_nonneg.mpr (cos_le_one y))]

theorem amplitude (x y v w : ℝ) :
    |-(sin x*v)*cos y-cos x*(sin y*w)| ≤ |x| * |v|+|y| * |w| := by
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_neg,abs_mul (sin x),abs_mul (cos x),abs_mul (sin y)]
  apply add_le_add
  · simpa using mul_le_mul (mul_le_mul_of_nonneg_right abs_sin_le_abs (abs_nonneg v))
      (abs_cos_le_one y) (abs_nonneg _) (by positivity : 0 ≤ |x| * |v|)
  · simpa using mul_le_mul (abs_cos_le_one x)
      (mul_le_mul_of_nonneg_right abs_sin_le_abs (abs_nonneg w)) (by positivity)
      (by norm_num : (0:ℝ) ≤ 1)

theorem difference {f g : ℝ → ℝ} {a b m : ℝ} (h : a < b)
    (df : ∀ t, HasDerivAt f (g t) t)
    (le : ∀ t ∈ Icc a b, |g t| ≤ m) :
    |f b-f a| ≤ m*(b-a) := by
  obtain ⟨t,ht,eq⟩ := exists_hasDerivAt_eq_slope f g h
    (fun t _ => (df t).continuousAt.continuousWithinAt) (fun t _ => df t)
  have u := le t (Ioo_subset_Icc_self ht)
  rw [eq,abs_div,abs_of_pos (sub_pos.mpr h),div_le_iff₀ (sub_pos.mpr h)] at u
  exact u

theorem freeze {G c d z p e : ℝ} (hd : d ≤ 1) (hc : 1-d ≤ c)
    (h : 0 ≤ G) (hz : G ≤ z) (hp : |p-c*z| ≤ e) :
    G-(d*G+e) ≤ p := by
  rw [abs_le] at hp
  linarith [mul_le_mul hc hz h ((sub_nonneg.mpr hd).trans hc)]

theorem noise {a b t r x y z : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hx : |x| ≤ a) (hy : |y| ≤ r) (hz : |z| ≤ b) :
    |y-((1-t)*x+t*z)| ≤ r+((1-t)*a+t*b) := by
  rw [abs_le] at hx hy hz ⊢
  have l := sub_nonneg.mpr ht.2
  constructor
  · linarith [mul_le_mul_of_nonneg_left hx.2 l,mul_le_mul_of_nonneg_left hz.2 ht.1]
  · linarith [mul_le_mul_of_nonneg_left hx.1 l,mul_le_mul_of_nonneg_left hz.1 ht.1]

end VirialLaw
