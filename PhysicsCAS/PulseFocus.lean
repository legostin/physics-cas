module

public import PhysicsCAS.PulseComparison
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Shoot through an arbitrary signed profile. Normalize the Dirichlet
column by time before taking the first parameter for which it has a zero.
This prevents the trivial zero at the launch from entering the argument. -/
@[expose] public section
noncomputable section
namespace Pulse
open Set Function Filter
open scoped Topology
set_option maxHeartbeats 2000000

variable {p : ℝ → ℝ} {T : ℝ}

theorem firstLoss {f : ℝ × ℝ → ℝ} (hc : Continuous f)
    (initial : ∀ t ∈ Icc 0 T, 0<f (0,t)) (base : ∀ z ∈ Icc (0:ℝ) 1, 0<f (z,0))
    (endpt : ∃ t ∈ Icc 0 T, f (1,t)≤0) :
    ∃ z ∈ Ioc (0:ℝ) 1, (∀ t ∈ Icc 0 T, 0≤f (z,t)) ∧
      ∃ t ∈ Ioc 0 T, f (z,t)=0 := by
  let D := (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) T) ∩ {q | f q≤0}
  have cp : IsCompact D := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_le hc continuous_const)
  obtain ⟨x,hx,m⟩ := endpt
  have ne : D.Nonempty := ⟨(1,x),⟨right_mem_Icc.mpr zero_le_one,hx⟩,m⟩
  obtain ⟨⟨z,t⟩,⟨⟨hz,h⟩,e⟩,minz⟩ := cp.exists_isMinOn ne continuous_fst.continuousOn
  change z ∈ Icc (0:ℝ) 1 at hz
  change t ∈ Icc (0:ℝ) T at h
  change f (z,t)≤0 at e
  have a : 0<z := lt_of_le_of_ne hz.1 fun eq =>
    (initial t h).not_ge (by rw [←eq] at e; exact e)
  have b : 0<t := lt_of_le_of_ne h.1 fun eq =>
    (base z hz).not_ge (by rw [←eq] at e; exact e)
  have pos (s) (hs : s ∈ Icc 0 T) : 0≤f (z,s) := by
    by_contra! neg
    have c : Continuous (fun r => f (r,s)) := hc.comp (by fun_prop)
    obtain ⟨u,hu,eq⟩ := intermediate_value_Icc' a.le c.continuousOn
      (show 0 ∈ Icc (f (z,s)) (f (0,s)) from ⟨neg.le,(initial s hs).le⟩)
    have l : z≤u := isMinOn_iff.mp minz (u,s) ⟨⟨⟨hu.1,hu.2.trans hz.2⟩,hs⟩,eq.le⟩
    rw [l.antisymm hu.2] at neg
    exact neg.ne eq
  exact ⟨z,⟨a,hz.2⟩,pos,t,⟨b,h.2⟩,e.antisymm (pos t h)⟩

namespace Family
variable (F : Family p T)

def ratio (q : ℝ × ℝ) := ∫ r in (0:ℝ)..1, (F.v q.1 (q.2*r)).2

theorem regular : Continuous F.ratio := by
  have c := F.vc
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f:=fun q : ℝ × ℝ => fun r => (F.v q.1 (q.2*r)).2)
    (c.comp (show Continuous (fun u : (ℝ × ℝ) × ℝ => (u.1.1,u.1.2*u.2)) by fun_prop)).snd 0 1

theorem launch {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) : F.ratio (z,0)=1 := by
  simp [ratio,(F.frame _ hz).right]

theorem quotient {z t : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc 0 T) :
    t*F.ratio (z,t)=(F.v z t).1 := by
  have h := F.frame _ hz
  rcases ht.1.eq_or_lt with eq|lt
  · rw [←eq,h.right]; simp
  have c : Continuous (fun u => (F.v z u).2) :=
    (F.vc.comp (show Continuous fun u : ℝ => (z,u) by fun_prop)).snd
  have j := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun u => (F.v z u).1) (f':=fun u => (F.v z u).2) (a:=0) (b:=t)
    (fun u hu => h.second.pos u (by rw [uIcc_of_le ht.1] at hu; exact ⟨hu.1,hu.2.trans ht.2⟩))
    (c.intervalIntegrable _ _)
  simp only [ratio,intervalIntegral.integral_comp_mul_left (fun s => (F.v z s).2) lt.ne',
    mul_zero,mul_one,smul_eq_mul,j,h.right,sub_zero,mul_inv_cancel_left₀ lt.ne']

theorem free (ht : 0≤T) :
    (∀ t ∈ Icc 0 T, F.ratio (0,t)=1) ∧ (cols (F.u 0 T) (F.v 0 T)).tr=2 := by
  have h := F.frame 0 (left_mem_Icc.mpr zero_le_one)
  have v (t) (a : t ∈ Icc 0 T) : (F.v 0 t).2=1 := by
    rw [fixed (g:=fun t => (F.v 0 t).2) (T:=T)
      (fun s hs => by simpa [scale] using h.second.vel s hs) a,h.right]
  have u (t) (a : t ∈ Icc 0 T) : (F.u 0 t).2=0 := by
    rw [fixed (g:=fun t => (F.u 0 t).2) (T:=T)
      (fun s hs => by simpa [scale] using h.first.vel s hs) a,h.left]
  have b (t) (a : t ∈ Icc 0 T) : (F.u 0 t).1=1 := by
    rw [fixed (g:=fun t => (F.u 0 t).1) (T:=T)
      (fun s hs => by simpa [u s hs] using h.first.pos s hs) a,h.left]
  have x (t) (a : t ∈ Icc 0 T) : (F.v 0 t).1=t := by
    have r := fixed (g:=fun s => (F.v 0 s).1-s) (T:=T) (fun s hs => by
      simpa [v s hs] using (h.second.pos s hs).fun_sub (hasDerivAt_id' s)) a
    simpa [h.right,sub_eq_zero] using r
  constructor
  · intro t a
    rcases a.1.eq_or_lt with e|e
    · rw [←e,F.launch (left_mem_Icc.mpr zero_le_one)]
    exact mul_left_cancel₀ e.ne' (by rw [F.quotient (left_mem_Icc.mpr zero_le_one) a,x t a,mul_one])
  · have m := right_mem_Icc.mpr ht
    simp only [Mat.tr,cols,b T m,v T m]
    norm_num

theorem focus {a b : ℝ} (h : Strong p T a b) :
    ∃ z ∈ Ioc (0:ℝ) 1, (F.v z T).1=0 ∧ (F.v z T).2<0 := by
  have tpos := (h.lo.trans h.span).trans_le h.hi
  have one := right_mem_Icc.mpr (zero_le_one : (0:ℝ)≤1)
  have u : Ray p T (F.v 1) := by
    simpa only [show scale p 1=p by funext t; simp [scale]] using (F.frame _ one).second
  obtain ⟨x,hx,h0⟩ := forceZero h u
  have hx' : x ∈ Icc 0 T := ⟨h.lo.le.trans hx.1,hx.2.trans h.hi⟩
  have sign : F.ratio (1,x) ≤ 0 := by
    by_contra! bad
    exact h0.not_gt ((F.quotient one hx') ▸ mul_pos (h.lo.trans_le hx.1) bad)
  obtain ⟨z,hz,m,t,ht,r⟩ := firstLoss F.regular
    (fun s hs => by rw [(F.free tpos.le).1 s hs]; norm_num)
    (fun z hz => by rw [F.launch hz]; norm_num) ⟨x,hx',sign⟩
  have j := F.frame z (Ioc_subset_Icc_self hz)
  have pos (s) (hs : s ∈ Icc 0 T) : 0≤(F.v z s).1 := by
    rw [←F.quotient (Ioc_subset_Icc_self hz) hs]
    exact mul_nonneg hs.1 (m _ hs)
  have tt := Ioc_subset_Icc_self ht
  have zero : (F.v z t).1=0 := by
    rw [←F.quotient (Ioc_subset_Icc_self hz) tt,r,mul_zero]
  have det := j.unit tt
  simp only [Mat.det,cols,zero,zero_mul,sub_zero] at det
  have eq : t=T := by
    apply ht.2.eq_or_lt.resolve_right
    intro lt
    have localMin : IsLocalMin (fun s => (F.v z s).1) t :=
      Filter.eventually_of_mem (Icc_mem_nhds ht.1 lt) (fun s hs => zero.le.trans (pos s hs))
    have c := localMin.hasDerivAt_eq_zero (j.second.pos _ tt)
    rw [c,mul_zero] at det
    exact zero_ne_one det
  subst t
  have left := (hasDerivAt_iff_tendsto_slope_left_right.mp (j.second.pos _ tt)).1
  have le : (F.v z T).2 ≤ 0 := by
    apply le_of_tendsto left
    filter_upwards [Ioo_mem_nhdsLT tpos] with s hs
    rw [slope_comm]
    exact (slope_nonpos_iff_of_le hs.2.le).mpr (zero.le.trans (pos s (Ioo_subset_Icc_self hs)))
  exact ⟨z,hz,zero,lt_of_le_of_ne le fun e => zero_ne_one (by rwa [e,mul_zero] at det)⟩

def trace (z : ℝ) := (cols (F.u z T) (F.v z T)).tr

theorem band {a b : ℝ} (h : Strong p T a b) {c : ℝ} (lc : -2≤c) (rc : c<2) :
    ∃ z ∈ Ioc (0:ℝ) 1, F.trace z=c := by
  have tpos := (h.lo.trans h.span).trans_le h.hi
  obtain ⟨w,hw,x,y⟩ := F.focus h
  have d := (F.frame w (Ioc_subset_Icc_self hw)).unit (right_mem_Icc.mpr tpos.le)
  simp only [Mat.det,cols,x,zero_mul,sub_zero] at d
  have low : F.trace w ≤ -2 := by
    apply le_of_mul_le_mul_right _ (neg_pos.mpr y)
    simp only [trace,Mat.tr,cols]
    nlinarith [sq_nonneg ((F.v w T).2+1)]
  have ct : Continuous F.trace :=
    ((F.uc.comp (show Continuous (fun z : ℝ => (z,T)) by fun_prop)).fst).add
      ((F.vc.comp (show Continuous (fun z : ℝ => (z,T)) by fun_prop)).snd)
  have zero : F.trace 0=2 := (F.free tpos.le).2
  obtain ⟨z,hz,e⟩ := intermediate_value_Icc' hw.1.le ct.continuousOn
    (show c ∈ Icc (F.trace w) (F.trace 0) from ⟨low.trans lc,rc.le.trans zero.ge⟩)
  exact ⟨z,⟨lt_of_le_of_ne hz.1 fun q => rc.ne (e.symm.trans (q ▸ zero)), hz.2.trans hw.2⟩,e⟩

end Family
end Pulse
