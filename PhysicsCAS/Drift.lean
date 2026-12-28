module

public import PhysicsCAS.Pendulum

/-! Necessary trends from a bounded forced oscillator and a periodic potential. -/
@[expose] public section
noncomputable section
namespace DriftLaw
open Real Set
set_option maxHeartbeats 2000000

theorem kernel (t : ℝ) : 140*|sin t| ≤ 99-50*cos (2*t) := by
  rw [cos_two_mul']
  have h := sq_nonneg (10*|sin t|-7)
  rw [sub_sq,mul_pow,sq_abs] at h
  linarith [sin_sq_add_cos_sq t]

/-- A smaller envelope than the pointwise sine bound for long arcs.
    The derivative of the rotating projection depends only on the drive. -/
theorem driven {x v f : ℝ → ℝ} {w r T : ℝ}
    (dx : ∀ t, HasDerivAt x (v t) t)
    (dv : ∀ t, HasDerivAt v (f t-w^2*x t) t)
    (ht : 0 ≤ T) (hr : 0 ≤ r) (hw : 0 < w)
    (hf : ∀ t ∈ Icc 0 T, |f t| ≤ r) :
    |x T-(x 0*cos (w*T)+(v 0/w)*sin (w*T))| ≤ r*((99*T*w+25)/(140*w^2)) := by
  let d (t : ℝ) := w*(T-t)
  let A (t : ℝ) := w^2*x t*cos (d t)+w*v t*sin (d t)
  let B (t : ℝ) := r*(99*w*t+25*sin (2*d t))
  have dd (t : ℝ) : HasDerivAt d (-w) t := by
    unfold d
    simpa using ((hasDerivAt_id' t).const_sub T).const_mul w
  have da (t : ℝ) : HasDerivAt A (w*f t*sin (d t)) t := by
    unfold A
    convert (((dx t).const_mul (w^2)).mul (dd t).cos).add
      (((dv t).const_mul w).mul (dd t).sin) using 1
    ring
  have db (t : ℝ) : HasDerivAt B (r*w*(99-50*cos (2*d t))) t := by
    unfold B
    convert (((hasDerivAt_id' t).const_mul (99*w)).add
      (((dd t).const_mul 2).sin.const_mul 25)).const_mul r using 1
    ring
  have est (t : ℝ) (h : t ∈ Icc 0 T) :
      |140*(w*f t*sin (d t))| ≤ r*w*(99-50*cos (2*d t)) := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_pos hw,abs_of_pos (by norm_num : (0:ℝ)<140)]
    have u := mul_le_mul (hf t h) (kernel (d t)) (by positivity) hr
    linarith [mul_le_mul_of_nonneg_right u hw.le]
  have u := EvolveLaw.decrease ht (fun t => ((da t).const_mul 140).sub (db t))
    (fun t h => sub_nonpos.mpr (abs_le.mp (est t h)).2)
  have l := EvolveLaw.decrease ht (fun t => ((da t).const_mul 140).neg.sub (db t))
    (fun t h => sub_nonpos.mpr (neg_le.mp (abs_le.mp (est t h)).1))
  simp only [A,B,d,Pi.sub_apply,Pi.neg_apply,sub_self,mul_zero,sin_zero,cos_zero,mul_one,
    add_zero,zero_add,sub_zero] at l u
  have b := mul_le_mul_of_nonneg_left (neg_one_le_sin (2*(w*T))) hr
  rw [mul_comm w T] at l u b
  rw [abs_le]
  constructor <;> field_simp <;> (try rw [mul_comm w T]) <;> linarith

theorem antipodes {x y a w R : ℝ} (hw : 0<w)
    (e : |y-(x*cos π+a*sin π)| ≤ R*π/w^2) :
    |(x+y)/2| ≤ R*π/(2*w^2) := by
  rw [cos_pi,sin_pi] at e
  rw [abs_le] at e ⊢
  constructor <;> field_simp at * <;> linarith

theorem phasor {a b A : ℝ} (p : 0 ≤ A) (h : a^2+b^2 ≤ A^2)
    (x y : ℝ) :
    |a*cos x+b*sin x-(a*cos y+b*sin y)| ≤ A*|x-y| := by
  let f (t : ℝ) := a*cos t + b*sin t
  let g (t : ℝ) := b*cos t-a*sin t
  have der (t : ℝ) : HasDerivAt f (g t) t := by
    unfold f g
    convert ((hasDerivAt_cos t).const_mul a).add ((hasDerivAt_sin t).const_mul b) using 1
    ring
  have bound (t : ℝ) : |g t| ≤ A := by
    apply le_of_sq_le_sq _ p
    rw [sq_abs]
    unfold g
    convert (PendulumLaw.rotate b (-a) t).trans (show b^2+(-a)^2 ≤ A^2 by linarith) using 1
    ring
  have one (u v : ℝ) (hle : u ≤ v) : |f v-f u| ≤ A*|v-u| := by
    obtain rfl | hlt := hle.eq_or_lt
    · simp
    obtain ⟨c,_,e⟩ := exists_hasDerivAt_eq_slope f g hlt
      (fun t _ => (der t).continuousAt.continuousWithinAt) (fun t _ => der t)
    have q := bound c
    rwa [e,abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hlt.ne'))] at q
  change |f x-f y| ≤ _
  rcases le_total y x with q|q
  · exact one y x q
  · rw [abs_sub_comm,abs_sub_comm x]
    exact one x y q

theorem sharpen {q t : ℝ} (hq : q ≤ 2) (h : 2*(1-cos t) ≤ q) :
    sin t ^ 2 ≤ q*(1-q/4) := by
  have a : 0 ≤ 1-q/2 := by linarith
  have b : 1-q/2 ≤ cos t := by linarith
  linarith [pow_le_pow_left₀ a b 2,sin_sq_add_cos_sq t]

theorem curvature {D m e g x : ℝ} (hD : 0 < D) (hm : 0 < m) (he : 0 < e)
    (hg : 0 < g) (hp : 2*(1-cos x) ≤ e/D)
    (hc : g ≤ m*D*|sin x|) (ht : m*e/g ≤ 2) :
    e/D ≤ 1/((g/(m*e))^2+1/4) := by
  have h : e/D ≤ m*e/g := by
    have bound := hc.trans (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _))
    field_simp
    linarith [mul_le_mul_of_nonneg_right bound he.le]
  have u := pow_le_pow_left₀ hg.le hc 2
  rw [mul_pow, sq_abs] at u
  have p := u.trans (mul_le_mul_of_nonneg_left (sharpen (h.trans ht) hp) (sq_nonneg _))
  field_simp at p ⊢
  linarith

theorem direct {x m b : ℝ} (hm : 0<m) (hx : |x| ≤ b) :
    |m*sin (x/m)-cos (x/m)*sin x| ≤ b^3*(1/6+2/(3*m^2)) := by
  have u := EvolveLaw.residual hm x
  have v := Real.abs_sub_sin_le x
  have w : |(1-cos (x/m))*sin x| ≤ (x/m)^2/2*|x| := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (cos_le_one _))]
    exact mul_le_mul (by linarith [one_sub_sq_div_two_le_cos (x:=x/m)])
      abs_sin_le_abs (abs_nonneg _) (by positivity)
  have r : m*sin (x/m)-cos (x/m)*sin x =
      m*sin (x/m)-x+(x-sin x)+(1-cos (x/m))*sin x := by ring
  rw [r]
  apply (abs_add_le _ _).trans
  apply (add_le_add ((abs_add_le _ _).trans (add_le_add u v)) w).trans
  have p := pow_le_pow_left₀ (abs_nonneg _) hx 3
  rw [div_pow, ← sq_abs x]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right p (sq_nonneg m)]

theorem softening {x m b : ℝ} (hm : 0<m) (hx : |x| ≤ b) (hb : b^2 ≤ 8) :
    |(1-b^2/8)*(m*sin (x/m))-cos (x/m)*sin x| ≤
    b^3*(1/24+b^2/120+2/(3*m^2)) := by
  have u := EvolveLaw.residual hm x
  have v := PendulumLaw.balanced (c:=1) (s:=b^2) hx le_rfl (by norm_num)
  simp only [one_mul,div_one,one_pow,sub_self,mul_zero,zero_mul] at v
  have w : |(1-cos (x/m))*sin x| ≤ (x/m)^2/2*|x| := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (cos_le_one _))]
    exact mul_le_mul (by linarith [one_sub_sq_div_two_le_cos (x:=x/m)])
      abs_sin_le_abs (abs_nonneg _) (by positivity)
  have j : |(1-b^2/8)*(m*sin (x/m)-x)| ≤ |x|^3/(6*m^2) := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr
      ⟨by linarith, by linarith [sq_nonneg b]⟩)).trans u
  have r : (1-b^2/8)*(m*sin (x/m))-cos (x/m)*sin x =
      (1-b^2/8)*(m*sin (x/m)-x)+(x-sin x-b^2*x/8)+(1-cos (x/m))*sin x := by ring
  rw [r]
  apply (abs_add_le _ _).trans
  apply (add_le_add ((abs_add_le _ _).trans (add_le_add j v)) w).trans
  have p := pow_le_pow_left₀ (abs_nonneg _) hx 3
  rw [div_pow,← sq_abs x]
  field_simp
  linarith

theorem drive {a b w u v L M s : ℝ}
    (hv : v^2+u^2 ≤ 1) (hf : a^2+b^2 ≤ L) (hm : L ≤ w*M) (h : w*M ≤ s^2) :
    (u*a+v*b)^2 ≤ s^2 := by
  have r := mul_le_of_le_one_right (show 0 ≤ a^2+b^2 by positivity) hv
  linarith [sq_nonneg (u*b-v*a)]

theorem quadratures {x v z d P w a k e : ℝ} (ha : 0 < a) (hp : 0 < P)
    (_hw : 0 < w) (hz : z^2 ≤ P^2*x^2) (hd : d^2 ≤ P^2*v^2)
    (hk : a ≤ k) (hb : a ≤ w^2) (hv : v^2+k*x^2 ≤ e) :
    z^2+(d/w)^2 ≤ P^2*e/a := by
  have u := (add_le_add le_rfl (mul_le_mul_of_nonneg_right hk (sq_nonneg x))).trans hv
  have j : (d/w)^2 ≤ P^2*v^2/a := by
    rw [div_pow]
    gcongr
  apply (add_le_add hz j).trans
  field_simp
  linarith [mul_le_mul_of_nonneg_left u (sq_nonneg P)]

/-- A trajectory-specific radius is essential when the leading potential
    is not fixed throughout the covering interval. -/
theorem cubicScale {u e D q a : ℝ} (he : 0<e)
    (hp : 0<D) (ha : 0<a) (h : u^2 ≤ e/(D*a)) (hq : e/D ≤ q) :
    (D*u^3)^2 ≤ e^2*(q/a^3) := by
  have k := pow_le_pow_left₀ (sq_nonneg u) h 3
  have m := mul_le_mul_of_nonneg_left k (sq_nonneg D)
  calc
    _ = D^2*(u^2)^3 := by ring
    _ ≤ D^2*(e/(D*a))^3 := m
    _ = e^2*((e/D)/a^3) := by field_simp
    _ ≤ _ := by gcongr

theorem energyScale {K S a e D l q m b : ℝ}
    (hk : 0<K) (hs : 0<S) (ha : 0<a) (hd : 0<D)
    (he : 0<e) (eq : D=K*S*l^4*a) (hq : e/D ≤ q) :
    m^4*K*a*e*b^2/(S*q) ≤ (b*K*m^2*a*l^2)^2 := by
  have qpos : 0<q := lt_of_lt_of_le (by positivity) hq
  have t := (div_le_iff₀ hd).mp hq
  rw [eq] at t
  field_simp
  linarith [mul_le_mul_of_nonneg_left t (show 0 ≤ m^4*b^2 by positivity)]

theorem sign {p x y d : ℝ} (h : (x-y)*p ≤ 0) (e : d ≤ x*p) :
    d ≤ y*p := by linarith

/-- The same level disappears. The time condition holds even for an unbounded
    half-line of nuisance slopes. Errors include the cost for free quadratures. -/
theorem eliminate {ι : Type} (s : Finset ι) (p r t y z e : ι → ℝ)
    (a b d : ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hrow : ∀ i ∈ s, r i*(y i-(a+b*t i+z i)) ≤ e i)
    (h0 : ∑ i ∈ s, p i*r i = 0)
    (h1 : (b-d)*(∑ i ∈ s, p i*r i*t i) ≤ 0) :
    (∑ i ∈ s, p i*(r i*(y i-d*t i)-e i)) ≤ ∑ i ∈ s, p i*r i*z i := by
  have u : (∑ i ∈ s, p i*(r i*(y i-d*t i)-e i)) ≤
      ∑ i ∈ s, (a*(p i*r i)+(b-d)*(p i*r i*t i)+p i*r i*z i) := by
    apply Finset.sum_le_sum
    intro i hi
    linarith [mul_le_mul_of_nonneg_left (hrow i hi) (hp i hi)]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,h0,mul_zero,zero_add] at u
  exact u.trans (add_le_of_nonpos_left h1)

theorem dual {a b x y A : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ A) :
    a*x+b*y ≤ A*(|a|+|b|) := by
  have u := mul_le_mul_of_nonneg_left hx (abs_nonneg a)
  have v := mul_le_mul_of_nonneg_left hy (abs_nonneg b)
  rw [← abs_mul] at u v
  linarith [(le_abs_self _).trans u,(le_abs_self _).trans v]

theorem extendBand {x y k m L : ℝ} (g : x ≤ y)
    (p : 0 ≤ L) (e : k ≤ L*x) (j : L*y < m) : k < m := by
  exact lt_of_le_of_lt (e.trans (mul_le_mul_of_nonneg_left g p)) j

theorem pair {a b t u x y h k A : ℝ} (p : h ≤ a+b*t+x) (q : a+b*u+y ≤ k)
    (hx : |x| ≤ A) (hy : |y| ≤ A) : h-k-2*A ≤ b*(t-u) := by
  linarith [(abs_le.mp hx).2,(abs_le.mp hy).1]

theorem recenter {a b l h J : ℝ} (ha : a ∈ Icc l h) (hb : b=(l+h)/2)
    (hj : h-l ≤ J) : |a-b| ≤ J/2 := by
  exact abs_le.mpr ⟨by linarith [ha.1],by linarith [ha.2]⟩

/-- Frequencies share one integer denominator. The margin has been multiplied
    by that denominator. The two sides of a cut also carry integer time moments. -/
structure Cell where
  stop : ℕ
  gap : ℕ
  cost : ℕ
  pos : ℕ
  neg : ℕ
  ahead : ℕ
  behind : ℕ

def Cell.ok (q : Cell) (l : ℕ) : Bool :=
  decide (l ≤ q.stop ∧ q.cost*(q.stop-l) < q.gap ∧
    q.pos = q.neg ∧ 0 < q.pos ∧ q.behind ≤ q.ahead)

def sweep (l h : ℕ) : List Cell → Bool
  | [] => decide (l = h)
  | q :: t => q.ok l && sweep q.stop h t

/-- Every real point between consecutive tick marks is certified.
    We do not test only the tick marks. -/
theorem cover {l h : ℕ} {s : List Cell} (hs : sweep l h s = true)
    (x : ℝ) (hx : x ∈ Icc (l:ℝ) h) (hn : s ≠ []) :
    ∃ q ∈ s, ∃ a : ℕ, x ∈ Icc (a:ℝ) q.stop ∧
      (q.cost:ℝ)*(x-a) < q.gap ∧ q.pos = q.neg ∧ q.behind ≤ q.ahead := by
  induction s generalizing l with
  | nil => contradiction
  | cons q t ih =>
    simp only [sweep,Cell.ok,Bool.and_eq_true,decide_eq_true_eq] at hs
    obtain ⟨⟨hle,g,p,_,d⟩,hs⟩ := hs
    by_cases here : x ≤ (q.stop:ℝ)
    · refine ⟨q,by simp,l,⟨hx.1,here⟩,?_,p,d⟩
      have e : (q.cost:ℝ)*(q.stop-(l:ℝ)) < q.gap := by
        simpa only [Nat.cast_mul,Nat.cast_sub hle] using
          (show ((q.cost*(q.stop-l):ℕ):ℝ) < q.gap by exact_mod_cast g)
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
        (by linarith : x-(l:ℝ) ≤ (q.stop:ℝ)-l) (Nat.cast_nonneg _)) e
    · have hne : t ≠ [] := by
        intro hnil
        subst t
        simp [sweep] at hs
        rw [hs] at here
        exact here hx.2
      obtain ⟨v,hv,h⟩ := ih hs ⟨(not_le.mp here).le,hx.2⟩ hne
      exact ⟨v,List.mem_cons_of_mem q hv,h⟩

end DriftLaw
