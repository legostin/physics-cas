module

public import PhysicsCAS.Exposure
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds

/-! Frequency selection and uniform errors for a nonlinear fast mode. -/
@[expose] public section
noncomputable section
namespace PendulumLaw
open Real Set
set_option maxHeartbeats 1600000

/-- A coefficient bracket suffices. The corrected frequency need not be monotone. -/
theorem tuning {f : ℝ → ℝ} {a b z L U w : ℝ}
    (h : a ≤ b) (ha : z ≤ a^2) (hb : z ≤ b^2)
    (hc : ContinuousOn f (Icc a b)) (hf : ∀ t ∈ Icc a b, f t ∈ Icc L U)
    (hl : U*(a^2-z) ≤ w) (hu : w ≤ L*(b^2-z)) :
    ∃ t ∈ Icc a b, f t*(t^2-z) = w := by
  have HK : ContinuousOn (fun t => f t*(t^2-z)) (Icc a b) :=
    hc.mul ((continuousOn_id.pow 2).sub continuousOn_const)
  exact intermediate_value_Icc h HK
    ⟨(mul_le_mul_of_nonneg_right (hf a ⟨le_rfl,h⟩).2 (sub_nonneg.mpr ha)).trans hl,
      hu.trans (mul_le_mul_of_nonneg_right (hf b ⟨h,le_rfl⟩).1 (sub_nonneg.mpr hb))⟩

theorem chebyshev {x b : ℝ} (h : |x| ≤ b) :
    |4*x^3-3*b^2*x| ≤ b^3 := by
  have p := mul_nonneg (sub_nonneg.mpr (abs_le.mp h).2) (sq_nonneg (2*x+b))
  have q := mul_nonneg (show 0 ≤ b+x by linarith [(abs_le.mp h).1]) (sq_nonneg (2*x-b))
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Pay the amplitude correction at the fitted norm even at the edge of the tube. -/
theorem cubic {x b s : ℝ} (h : |x| ≤ b) (hs : s ≤ b^2) :
    |x^3-3*s*x/4| ≤ b^3/4+3*(b^2-s)*b/4 := by
  have e := abs_le.mp (chebyshev h)
  have u := mul_le_mul_of_nonneg_left (abs_le.mp h).2 (sub_nonneg.mpr hs)
  have v := mul_le_mul_of_nonneg_left (abs_le.mp h).1 (sub_nonneg.mpr hs)
  exact abs_le.mpr ⟨by linarith [e.1], by linarith [e.2]⟩

theorem fifth (u : ℝ) :
    |u-sin u-u^3/6| ≤ |u|^5/120 := by
  wlog h : 0 ≤ u
  · have e := this (-u) (by linarith)
    rw [sin_neg,abs_neg,show -u - -sin u - (-u)^3/6 = -(u-sin u-u^3/6) by ring,abs_neg] at e
    exact e
  rw [abs_of_nonneg h]
  have p := sin_ge_sub_cube h
  have q := sin_le_sub_cube_add_pow_five h
  exact abs_le.mpr ⟨by linarith,by linarith [show 0 ≤ u^5 by positivity]⟩

theorem balanced {x b c s : ℝ} (h : |x| ≤ b) (hs : s ≤ b^2) (hc : 0 < c) :
    |x-sin (c*x)/c-c^2*s*x/8| ≤
      c^2*(b^3/4+3*(b^2-s)*b/4)/6 + c^4*b^5/120 := by
  have e : x-sin (c*x)/c-c^2*s*x/8 =
      c^2*(x^3-3*s*x/4)/6 + (c*x-sin (c*x)-(c*x)^3/6)/c := by
    field_simp
    ring
  rw [e]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg c),abs_of_pos (by norm_num : (0:ℝ) < 6)]
    gcongr
    exact cubic h hs
  · rw [abs_div,abs_of_pos hc]
    apply (div_le_div_of_nonneg_right (fifth (c*x)) hc.le).trans
    rw [abs_mul,abs_of_pos hc]
    calc
      _ ≤ (c*b)^5/120/c := by gcongr
      _ = _ := by field_simp

theorem linearized (x c s K : ℝ) :
    K*(1-c^2*s/8)*x - K*sin (c*x)/c = K*(x-sin (c*x)/c-c^2*s*x/8) := by ring

theorem rotate (x y t : ℝ) : (x*cos t + y*sin t)^2 ≤ x^2 + y^2 := by
  have h := congrArg (fun z => (x^2+y^2)*z) (sin_sq_add_cos_sq t)
  linarith [sq_nonneg (x*sin t-y*cos t)]

theorem slow {x v f : ℝ → ℝ} {r T : ℝ}
    (dx : ∀ t, HasDerivAt x (v t) t) (dv : ∀ t, HasDerivAt v (f t) t)
    (x0 : x 0=0) (v0 : v 0=0) (ht : 0 ≤ T)
    (hf : ∀ t ∈ Icc 0 T, |f t| ≤ r) :
    |x T| ≤ r*T^2/2 := by
  have one {u w g : ℝ → ℝ}
      (du : ∀ t, HasDerivAt u (w t) t) (dw : ∀ t, HasDerivAt w (g t) t)
      (h0 : u 0=0) (h1 : w 0=0) (hg : ∀ t ∈ Icc 0 T, g t ≤ r) :
      u T ≤ r*T^2/2 := by
    have b : ∀ t ∈ Icc 0 T, w t ≤ r*t := by
      intro t h
      have e := EvolveLaw.decrease h.1
        (fun t => (dw t).sub ((hasDerivAt_id' t).const_mul r)) (by
          intro s hs
          simpa using sub_nonpos.mpr (hg s ⟨hs.1,hs.2.trans h.2⟩))
      simpa [h1] using e
    have d (t : ℝ) : HasDerivAt (fun q => r*q^2/2) (r*t) t := by
      convert (((hasDerivAt_id' t).pow 2).const_mul r).div_const 2 using 1
      ring
    have e := EvolveLaw.decrease ht (fun t => (du t).sub (d t))
      (fun t h => sub_nonpos.mpr (b t h))
    simpa [h0] using e
  exact abs_le.mpr ⟨neg_le.mp (one (fun t => (dx t).neg) (fun t => (dv t).neg)
    (by simp [x0]) (by simp [v0]) (fun t h => neg_le.mp (abs_le.mp (hf t h)).1)),
    one dx dv x0 v0 (fun t h => (abs_le.mp (hf t h)).2)⟩

theorem sensitivity (z : ℝ) : |sin z - z*cos z| ≤ min (|z|^3/3) (1+|z|) := by
  refine le_min ?_ ((abs_sub _ _).trans (add_le_add (abs_sin_le_one _) ?_))
  · wlog h : 0 ≤ z
    · have e := this (-z) (by linarith)
      rw [sin_neg,cos_neg,abs_neg,show -sin z - -z*cos z = -(sin z-z*cos z) by ring,abs_neg] at e
      exact e
    let f (t : ℝ) := sin t-t*cos t
    have df (t : ℝ) : HasDerivAt f (t*sin t) t := by
      unfold f
      convert (hasDerivAt_sin t).sub ((hasDerivAt_id' t).mul (hasDerivAt_cos t)) using 1
      ring
    have dg (t : ℝ) : HasDerivAt (fun s => s^3/3) (t^2) t := by
      convert ((hasDerivAt_id' t).pow 3).div_const 3 using 1
      ring
    have p (t : ℝ) (_ht : t ∈ Icc 0 z) : |t*sin t| ≤ t^2 := by
      rw [abs_mul, ← sq_abs, sq]
      exact mul_le_mul_of_nonneg_left abs_sin_le_abs (abs_nonneg _)
    have u := EvolveLaw.decrease h (fun t => (df t).sub (dg t))
      (fun t ht => sub_nonpos.mpr (abs_le.mp (p t ht)).2)
    have v := EvolveLaw.decrease h (fun t => (df t).neg.sub (dg t))
      (fun t ht => sub_nonpos.mpr (neg_le.mp (abs_le.mp (p t ht)).1))
    simp [f] at u v
    rw [abs_of_nonneg h]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)

theorem radius {x a b : ℝ} (ha : 0 < a) (h : a ≤ b) :
    |b*sin (x/b)-a*sin (x/a)| ≤
      (b-a)*min ((|x|/a)^3/3) (1+|x|/a) := by
  obtain rfl | p := h.eq_or_lt
  · simp
  let f (r : ℝ) := r*sin (x/r)
  let g (r : ℝ) := sin (x/r)-(x/r)*cos (x/r)
  have d (r : ℝ) (hr : 0 < r) : HasDerivAt f (g r) r := by
    unfold f g
    convert (hasDerivAt_id' r).mul ((HasDerivAt.div (hasDerivAt_const r x)
      (hasDerivAt_id' r) hr.ne').sin) using 1
    simp only [Pi.div_apply]
    field_simp
    ring
  obtain ⟨c,hc,e⟩ := exists_hasDerivAt_eq_slope f g p
    (fun t ht => (d t (ha.trans_le ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => d t (ha.trans ht.1))
  have l : |x / c| ≤ |x| / a := by
    rw [abs_div, abs_of_pos (ha.trans hc.1)]
    gcongr
    exact hc.1.le
  have bound : |g c| ≤ min ((|x|/a)^3/3) (1+|x|/a) := by
    apply (sensitivity (x/c)).trans
    gcongr
  rw [e,abs_div,abs_of_pos (sub_pos.mpr p),div_le_iff₀ (sub_pos.mpr p),mul_comm] at bound
  exact bound

theorem product {x y a b u v A B : ℝ}
    (h : |x-a| ≤ u) (g : |y-b| ≤ v) (ha : |a| ≤ A) (hy : |y| ≤ B) :
    |x*y-a*b| ≤ u*B + A*v := by
  rw [show x*y-a*b=(x-a)*y+a*(y-b) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul h hy (abs_nonneg _) ((abs_nonneg _).trans h))
    (mul_le_mul ha g (abs_nonneg _) ((abs_nonneg _).trans ha))

theorem interpolate {x y l h t : ℝ} (p : x ∈ Icc l h) (q : y ∈ Icc l h)
    (r : t ∈ Icc (0:ℝ) 1) : (1-t)*x+t*y ∈ Icc l h := by
  have u := sub_nonneg.mpr r.2
  constructor
  · linarith [mul_le_mul_of_nonneg_left p.1 u,mul_le_mul_of_nonneg_left q.1 r.1]
  · linarith [mul_le_mul_of_nonneg_left p.2 u,mul_le_mul_of_nonneg_left q.2 r.1]

theorem excess {u A b z d : ℝ} (h : |z| ≤ A) (e : d ≤ u-A-b) :
    d ≤ u+z-b := by linarith [(abs_le.mp h).1]

/-- The force law saturates even on very long slow excursions. -/
theorem cap (x y : ℝ) :
    (sin x*cos y)^2+(sin y*cos x)^2 ≤ 1 := by
  have c : (sin x*cos y)^2+(sin y*cos x)^2+(sin x*sin y)^2+(cos x*cos y)^2 =
      (sin x^2+cos x^2)*(sin y^2+cos y^2) := by ring
  rw [sin_sq_add_cos_sq,sin_sq_add_cos_sq] at c
  linarith [sq_nonneg (sin x*sin y),sq_nonneg (cos x*cos y)]

theorem conflict {a b c d t : ℝ} (ha : b < a) (hb : d < c)
    (ht : t ∈ Icc (0:ℝ) 1) :
    (1-t)*b+t*d < (1-t)*a+t*c := by
  have h := sub_nonneg.mpr ht.2
  obtain he|hp := ht.1.eq_or_lt
  · rw [← he]
    simpa
  linarith [mul_le_mul_of_nonneg_left ha.le h, mul_lt_mul_of_pos_left hb hp]

end PendulumLaw
