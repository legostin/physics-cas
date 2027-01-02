module

public import PhysicsCAS.PulseResult

/-! A universal lower bound on peak focusing. A mirror through four
unit pulses cannot be arbitrarily weak. This supplies a robust internal
test even though the tuned amplitudes are implicit. -/
@[expose] public section
noncomputable section
namespace Pulse
open Real Set Function Filter
open scoped Topology
set_option maxHeartbeats 2100000

def critical := (π/4)^2

variable {p : ℝ → ℝ}

theorem firstFocus {F : Family p 4} (a : Transfer p 4 flip) :
    ∃ t ∈ Ioc (0:ℝ) 4, (F.v 1 t).1=0 ∧ (F.v 1 t).2≤0 ∧
      ∀ s ∈ Ioo (0:ℝ) t, 0<(F.v 1 s).1 := by
  have one := right_mem_Icc.mpr (zero_le_one : (0:ℝ)≤1)
  have h := F.frame _ one
  have k : Ray p 4 (F.v 1) := by
    simpa only [show scale p 1=p by funext u; simp [scale]] using h.second
  let f := fun t => F.ratio (1,t)
  have cf : Continuous f := F.regular.comp (show Continuous (fun t : ℝ => ((1:ℝ),t)) by fun_prop)
  have g : f 0=1 := F.launch one
  have v4 := a.effect k
  rw [h.right,flipRun] at v4
  have z : f 4=0 := by
    have eq := F.quotient one (right_mem_Icc.mpr (by norm_num))
    rw [v4] at eq
    change 4*f 4= -0 at eq
    linarith
  let W := Icc (0:ℝ) 4 ∩ {s | f s=0}
  have cp : IsCompact W := isCompact_Icc.inter_right (isClosed_eq cf continuous_const)
  obtain ⟨t,⟨ht,eq⟩,m⟩ := cp.exists_isMinOn
    (show W.Nonempty from ⟨4,right_mem_Icc.mpr (by norm_num),z⟩) continuous_id.continuousOn
  change f t=0 at eq
  have t0 : 0<t := lt_of_le_of_ne ht.1 (by intro e; rw [←e,g] at eq; exact one_ne_zero eq)
  have e : (F.v 1 t).1=0 := by
    rw [←F.quotient one ht]
    change t*f t=0
    rw [eq,mul_zero]
  have pos (s) (hs : s ∈ Ioo (0:ℝ) t) : 0<(F.v 1 s).1 := by
    have u : s ∈ Icc (0:ℝ) 4 := ⟨hs.1.le,hs.2.le.trans ht.2⟩
    rw [←F.quotient one u]
    apply mul_pos hs.1
    by_contra! bad
    obtain ⟨x,hx,r⟩ := intermediate_value_Icc' hs.1.le cf.continuousOn
      (show 0 ∈ Icc (f s) (f 0) from ⟨bad,zero_le_one.trans g.ge⟩)
    have l : t≤x := isMinOn_iff.mp m x ⟨⟨hx.1,hx.2.trans u.2⟩,r⟩
    exact (hx.2.trans_lt hs.2).not_ge l
  refine ⟨t,⟨t0,ht.2⟩,e,?_,pos⟩
  apply le_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp (k.pos _ ht)).1
  filter_upwards [Ioo_mem_nhdsLT t0] with s hs
  rw [slope_comm]
  exact (slope_nonpos_iff_of_le hs.2.le).mpr (e.le.trans (pos s hs).le)

theorem strength (hp : Continuous p) (h0 : p 0=0) (a : Transfer p 4 flip) :
    ∃ t ∈ Icc (0:ℝ) 4, critical<p t := by
  by_contra! low
  obtain ⟨F⟩ := family hp (by norm_num : (0:ℝ)≤4)
  obtain ⟨t,ht,e,d,pos⟩ := firstFocus (F:=F) a
  have k : Ray p 4 (F.v 1) := by
    simpa only [show scale p 1=p by funext u; simp [scale]] using
      (F.frame 1 (right_mem_Icc.mpr zero_le_one)).second
  let w := fun s => (F.v 1 s).2 * sin (π/4*s) - (F.v 1 s).1*(π/4*cos (π/4*s))
  have g (s) (hs : s ∈ Icc 0 t) :
      HasDerivAt w ((critical-p s)*(F.v 1 s).1*sin (π/4*s)) s := by
    have u : s ∈ Icc (0:ℝ) 4 := ⟨hs.1,hs.2.trans ht.2⟩
    have i := (hasDerivAt_id' s).const_mul (π/4)
    convert ((k.vel _ u).fun_mul i.sin).fun_sub
      ((k.pos _ u).fun_mul (i.cos.const_mul (π/4))) using 1
    unfold critical
    ring
  have ss (s) (hs : s ∈ Ioo (0:ℝ) t) : 0<sin (π/4*s) := by
    apply sin_pos_of_pos_of_lt_pi
    · have := hs.1; positivity
    nlinarith [mul_pos pi_pos (sub_pos.mpr (hs.2.trans_le ht.2))]
  have up : MonotoneOn w (Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun s hs => (g s hs).continuousAt.continuousWithinAt)
      (fun s hs => (g s (interior_subset hs)).differentiableAt.differentiableWithinAt) ?_
    intro s hs
    have u := interior_subset hs
    rw [interior_Icc] at hs
    rw [(g s u).deriv]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (low s ⟨u.1,u.2.trans ht.2⟩))
      (pos s hs).le) (ss s hs).le
  have w0 : w 0=0 := by simp [w,(F.frame 1 (right_mem_Icc.mpr zero_le_one)).right]
  have close : w t≤0 := by
    have si := sin_nonneg_of_nonneg_of_le_pi (x:=π/4*t)
      (mul_nonneg (by positivity) ht.1.le) (by nlinarith [mul_le_mul_of_nonneg_left ht.2 pi_pos.le])
    unfold w
    rw [e,zero_mul,sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg d si
  have h : p 0<critical := by rw [h0]; unfold critical; positivity
  have nb : ∀ᶠ s in 𝓝[>] (0:ℝ), p s<critical :=
    (hp.continuousAt.continuousWithinAt (s:=Ioi 0)).eventually (gt_mem_nhds h)
  obtain ⟨s,ps,hs⟩ := (nb.and (Ioo_mem_nhdsGT ht.1)).exists
  have u := Ioo_subset_Icc_self hs
  have m : IsLocalMax w s := by
    apply Filter.eventually_of_mem (Icc_mem_nhds hs.1 hs.2)
    intro x hx
    have l := up (left_mem_Icc.mpr ht.1.le) u u.1
    exact (up hx (right_mem_Icc.mpr ht.1.le) hx.2).trans (close.trans (w0 ▸ l))
  exact (mul_pos (mul_pos (sub_pos.mpr ps) (pos s hs)) (ss s hs)).ne'
    (m.hasDerivAt_eq_zero (g s u))

theorem plateauUnit (s : ℝ) : plateau s ∈ Icc (0:ℝ) 1 := by
  have v := smoothTransition.nonneg (4*s)
  have u := smoothTransition.nonneg (4*(1-s))
  exact ⟨mul_nonneg v u,(mul_le_of_le_one_right v
    (smoothTransition.le_one (4*(1-s)))).trans (smoothTransition.le_one _)⟩

theorem peakBound {r z : ℝ} (hr : r≤1) (hz : 0<z) {t : ℝ} (ht : t ∈ Icc 0 4) :
    first plateau r z t≤z := by
  have b := smoothPulse
  have y (s : ℝ) : plateau s^2 ≤ 1 := by
    have a := plateauUnit s
    simpa using pow_le_pow_left₀ a.1 a.2 2
  have m (s) (hs : s ∈ Icc (0:ℝ) 2) : first plateau r z s≤z := by
    unfold first
    rcases le_total s 1 with l|l
    · rw [cell0 (b.piece _) (b.piece _) s ⟨hs.1,l⟩,part]
      exact mul_le_of_le_one_right hz.le (y s)
    have j := cell1 (b.piece z) (b.piece (z*r)) (s-1)
      ⟨by linarith,by linarith [hs.2]⟩
    rw [show 1+(s-1)=s by ring] at j
    rw [j,part]
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hz.le hr)
      (sq_nonneg _)).trans (mul_le_of_le_one_right hz.le (y _))
  rcases le_total t 2 with l|l
  · exact m t ⟨ht.1,l⟩
  have u : t-2 ∈ Icc (0:ℝ) 2 := ⟨by linarith,by linarith [ht.2]⟩
  have j := period (b.piece z) (b.piece (z*r)) (t-2) u
  rw [show 2+(t-2)=t by ring] at j
  exact j.le.trans (m _ u)

theorem tunedLower {r z c : ℝ} (hr : r≤1)
    (h : Brinkmann.Match (first plateau r z) (second plateau r z) (field plateau r z) r c)
    (hz : 0<z) : critical<z := by
  let p := first plateau r z
  have g := h.solution
  obtain ⟨M,u⟩ := transfer g.left.continuous (by norm_num : (0:ℝ)≤4)
  have a : Transfer p 4 flip := by
    refine ⟨by norm_num [flip,Mat.det],?_⟩
    intro y hy
    obtain ⟨x1,y1,v,w,k,i,_⟩ := h.beam.existsBeam 0 0 (y 0) (0,0)
    rw [u.effect hy,←i,←u.effect k.rays.1,(h.beam.exit k).1,flipRun]
  obtain ⟨t,ht,l⟩ := strength g.left.continuous (g.outside 0 (Or.inl le_rfl)).1 a
  exact l.trans_le (peakBound hr hz ht)

theorem limited {r : ℝ} (hr : r ∈ Icc (-1:ℝ) 1) :
    ∃ z ∈ Ioc critical 48,
      Brinkmann.Match (first plateau r z) (second plateau r z) (field plateau r z) r z := by
  obtain ⟨z,m⟩ := Brinkmann.realize smoothPulse hr.1
  exact ⟨z,⟨tunedLower hr.2 m m.scaleBound.1,m.scaleBound.2⟩,m⟩

/-- The threshold is sufficient, with a closed error band. -/
theorem robust {p q E : ℝ → ℝ} {z : ℝ} (m : Brinkmann.Match p q E 1 z)
    (hz : critical<z) {reading x y : ℝ}
    (h : |reading-Brinkmann.ricci p q (1/2) x y Rosen.Axis.S Rosen.Axis.S|≤critical) :
    critical<reading := by
  rw [(m.read x y).2.2,abs_le] at h
  linarith

/-- Unknown scales and two noisy internal tidal coefficients. -/
theorem distinctRatios {r s z w a b err : ℝ}
    (u : critical<z) (hs : s ∈ Icc (-1:ℝ) 1) (ne : r≠s)
    (noise : 4*err≤critical*|r-s|) (xa : |a-z|≤err) (xb : |a-w|≤err)
    (ya : |b-z*r|≤err) (yb : |b-w*s|≤err) : False := by
  have t : |s|≤1 := abs_le.mpr hs
  have X : |w-z|≤2*err := by
    rw [abs_le] at xa xb ⊢
    constructor <;> linarith
  have Y : |z*r-w*s|≤2*err := by
    rw [abs_le] at ya yb ⊢
    constructor <;> linarith
  have j : |(w-z)*s|≤2*err := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) t).trans X
  have l : z*|r-s|≤4*err := by
    have k : 0<critical := by unfold critical; positivity
    rw [←abs_of_pos (k.trans u),←abs_mul,
      show z*(r-s)=z*r-w*s+(w-z)*s by ring]
    exact (abs_add_le _ _).trans (by linarith)
  exact (mul_lt_mul_of_pos_right u (abs_pos.mpr (sub_ne_zero.mpr ne))).not_ge
    (l.trans noise)

end Pulse
