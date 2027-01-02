module

public import PhysicsCAS.BeamGate

/-! Bounds on optical displacements and on the Maxwell square root. The algebraic budget can be solved before constructing any wave. -/
@[expose] public section
noncomputable section
namespace Beam
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 2300000

variable {n e d a : ℝ} {f g : ℝ → ℝ}

structure Budget (n e d : ℝ) : Prop where
  side : 4≤n
  size : 0<e
  small : e≤1
  pos : 0<d
  safe : d*(16+e^2)<1
  span : 2≤d*(n-2)

def cover (g : ℝ → ℝ) (e a t : ℝ) := 1-a*e^2*g t
def lens (g : ℝ → ℝ) (e a t : ℝ) := 1 / cover g e a t ^ 2
def mean (f : ℝ → ℝ) (e s : ℝ) := cosh (2*e*f s)

theorem Budget.cushion (b : Budget n e d) (h : Gate n f g)
    (ha : a ∈ Icc 0 d) (s : ℝ) : 16*d<cover g e a s := by
  have l := mul_le_mul_of_nonneg_right ha.2 (sq_nonneg e)
  have k := (mul_le_of_le_one_right (mul_nonneg ha.1 (sq_nonneg e)) (h.unit s).2).trans l
  unfold cover
  linarith [b.safe]

theorem Budget.positive (b : Budget n e d) (h : Gate n f g)
    (ha : a ∈ Icc 0 d) (s : ℝ) : 0<cover g e a s :=
  (mul_pos (by norm_num) b.pos).trans (b.cushion h ha s)

theorem Budget.lensCont (b : Budget n e d) (h : Gate n f g)
    (ha : a ∈ Icc 0 d) : Continuous (lens g e a) := by
  have r : Continuous (cover g e a) := by have := h.gs.continuous; unfold cover; fun_prop
  exact continuous_const.div (r.pow 2) (fun s => pow_ne_zero _ (b.positive h ha s).ne')

theorem Budget.lensLower (b : Budget n e d) (h : Gate n f g)
    (ha : a ∈ Icc 0 d) (s : ℝ) : 1+2*a*e^2*g s ≤ lens g e a s := by
  have l := b.positive h ha s
  rw [lens,le_div_iff₀ (by positivity : 0<cover g e a s ^ 2)]
  unfold cover at *
  have w := mul_nonneg (sq_nonneg (a*e^2*g s)) (show 0≤3-2*(a*e^2*g s) by linarith)
  linarith

theorem Gate.meanCont (h : Gate n f g) (e : ℝ) : Continuous (mean f e) := by
  have := h.fs.continuous
  unfold mean
  fun_prop

theorem meanMax (b : Budget n e d) (h : Gate n f g) (s : ℝ) : mean f e s≤1+e^2 := by
  have j : |2*e*f s|≤e := by
    have u := mul_le_mul_of_nonneg_left (h.small s) (show 0≤2*e by linarith [b.size])
    rw [abs_mul,abs_of_nonneg (show 0≤2*e by linarith [b.size])]
    linarith
  have p := j.trans b.small
  have r := (abs_le.mp (abs_exp_sub_one_sub_id_le p)).2
  have q := (abs_le.mp (abs_exp_sub_one_sub_id_le (x:=-(2*e*f s)) (by rwa [abs_neg]))).2
  have w := pow_le_pow_left₀ (abs_nonneg _) j 2
  rw [sq_abs] at w
  rw [mean,cosh_eq]
  linarith

theorem mirrorIntegral (h : Gate n f g) (e : ℝ) :
    prim (fun s => exp (2*e*f s)) 1=prim (mean f e) 1 ∧
    prim (fun s => exp (-(2*e*f s))) 1=prim (mean f e) 1 := by
  have cf := h.fs.continuous
  have cp : Continuous fun s => exp (2*e*f s) := by fun_prop
  have cm : Continuous fun s => exp (-(2*e*f s)) := by fun_prop
  have a : (∫ s in (0:ℝ)..1, exp (-(2*e*f s)))=∫ s in (0:ℝ)..1, exp (2*e*f s) := by
    simpa [h.reflect] using intervalIntegral.integral_comp_sub_left (a:=0) (b:=1)
      (fun s => exp (2*e*f s)) 1
  simp only [prim,mean,cosh_eq]
  rw [intervalIntegral.integral_div,intervalIntegral.integral_add (cp.intervalIntegrable _ _)
    (cm.intervalIntegrable _ _),a]
  constructor <;> ring

theorem primStrict (hf : Continuous f) (hg : Continuous g)
    (le : ∀ t ∈ Icc (0:ℝ) 1, f t≤g t) (lt : ∃ t ∈ Icc (0:ℝ) 1, f t<g t) :
    prim f 1<prim g 1 :=
  intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    zero_lt_one hf.continuousOn hg.continuousOn (fun t ht => le t (Ioc_subset_Icc_self ht)) lt

theorem lowerWindow (hf : Continuous f) {a c u v : ℝ}
    (l : 0≤a) (m : a≤c) (r : c≤1)
    (lo : ∀ t, u≤f t) (hi : ∀ t ∈ Icc a c, v≤f t) :
    u*a+v*(c-a)+u*(1-c)≤prim f 1 := by
  have aux {x y z : ℝ} (w : x≤y) (p : ∀ t ∈ Icc x y,z≤f t) :
      z*(y-x)≤prim f y-prim f x := by
    have j := intervalIntegral.integral_mono_on (μ:=volume) w
      (continuous_const.intervalIntegrable _ _) (hf.intervalIntegrable _ _) p
    rw [primAdd hf x y,add_sub_cancel_left,mul_comm]
    simpa only [intervalIntegral.integral_const,smul_eq_mul] using j
  have k := aux (z:=u) l (fun t _ => lo t)
  rw [prim0] at k
  linarith [aux m hi,aux (z:=u) r (fun t _ => lo t)]

theorem Budget.upper (b : Budget n e d) (h : Gate n f g) :
    prim (mean f e) 1 ≤ 1+2*(1/n)*e^2 := by
  have hn : 0<n := by linarith [h.wide]
  have j : 1/n ≤ 1/2 := by rw [div_le_iff₀ hn]; linarith [h.wide]
  have k : 0≤1/n := by positivity
  have l := lowerWindow (f:=fun t => -mean f e t) (h.meanCont e).neg k
    (by linarith : 1/n≤1-1/n) (by linarith) (u:=-(1+e^2)) (v:=-1)
    (fun t => neg_le_neg (meanMax b h t)) (fun t ht => by simp [mean,(h.middle t ht).1])
  unfold prim at *
  rw [intervalIntegral.integral_neg] at l
  linarith

theorem Budget.lower (b : Budget n e d) (h : Gate n f g) :
    1+2*(1/n)*e^2≤prim (lens g e d) 1 := by
  have hn : 0<n := by linarith [h.wide]
  have j : 1/n ≤ 1/2 := by rw [div_le_iff₀ hn]; linarith [h.wide]
  have k : 0≤1/n := by positivity
  have hd : d ∈ Icc (0:ℝ) d := ⟨b.pos.le,le_rfl⟩
  refine le_trans ?_ (lowerWindow (b.lensCont h hd) k (by linarith : 1/n≤1-1/n)
    (by linarith) (u:=1) (v:=1+d*e^2) ?_ ?_)
  · have q := mul_le_mul_of_nonneg_right b.span (div_nonneg (sq_nonneg e) hn.le)
    field_simp at q ⊢
    linarith
  · intro s
    apply le_trans _ (b.lensLower h hd s)
    have := b.pos
    have := (h.unit s).1
    exact le_add_of_nonneg_right (by positivity)
  · intro s hs
    apply le_trans _ (b.lensLower h hd s)
    linarith [mul_le_mul_of_nonneg_left (h.middle s hs).2
      (mul_nonneg b.pos.le (sq_nonneg e))]

end Beam
