module

public import PhysicsCAS.Vacuum
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds

/-! Enclosing a nonlinear orbit by a reference pair of oscillators. -/
@[expose] public section
noncomputable section
namespace EvolveLaw
open Set Real
set_option maxHeartbeats 1600000

theorem decrease {f g : ℝ → ℝ} {T : ℝ} (ht : 0 ≤ T)
    (hf : ∀ t, HasDerivAt f (g t) t)
    (le : ∀ t ∈ Icc 0 T, g t ≤ 0) : f T ≤ f 0 := by
  rcases ht.eq_or_lt with e|p
  · rw [e]
  obtain ⟨u,hu,eq⟩ := exists_hasDerivAt_eq_slope f g p
    (fun t _ => (hf t).continuousAt.continuousWithinAt) (fun t _ => hf t)
  have h := le u (Ioo_subset_Icc_self hu)
  rw [eq,div_le_iff₀ (sub_pos.mpr p)] at h
  linarith

/-- Regularization at zero initial energy avoids division by zero. -/
theorem regular {x v f : ℝ → ℝ} {w r e T : ℝ}
    (dx : ∀ t, HasDerivAt x (v t) t)
    (dv : ∀ t, HasDerivAt v (f t-w^2*x t) t)
    (x0 : x 0=0) (v0 : v 0=0)
    (ht : 0 ≤ T) (he : 0 < e)
    (hf : ∀ t ∈ Icc 0 T, |f t| ≤ r) :
    Real.sqrt (v T^2+(w*x T)^2+e^2) ≤ e+r*T := by
  let y := fun t => v t^2+(w*x t)^2+e^2
  let g := fun t => (2*v t*f t)/(2*Real.sqrt (y t))-r
  have py (t) : 0 < y t := by unfold y; positivity
  have der (t) : HasDerivAt y (2*v t*f t) t := by
    unfold y
    convert (((dv t).pow 2).add (((dx t).const_mul w).pow 2)).add_const (e^2) using 1
    ring
  have h : ∀ t, HasDerivAt (fun u => Real.sqrt (y u)-r*u) (g t) t := by
    intro t
    simpa only [g,mul_one,Pi.sub_def] using ((der t).sqrt (py t).ne').sub ((hasDerivAt_id' t).const_mul r)
  have le : ∀ t ∈ Icc 0 T, g t ≤ 0 := by
    intro t hu
    have a : |v t| ≤ Real.sqrt (y t) := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [sq_abs,Real.sq_sqrt (py t).le]
      unfold y
      linarith [sq_nonneg (w*x t), sq_nonneg e]
    have c := mul_le_mul a (hf t hu) (abs_nonneg _) (Real.sqrt_nonneg _)
    rw [← abs_mul] at c
    unfold g
    rw [sub_nonpos,div_le_iff₀ (mul_pos (by norm_num) (Real.sqrt_pos.mpr (py t)))]
    nlinarith only [(le_abs_self _).trans c]
  have h0 : y 0=e^2 := by simp [y,v0,x0]
  have comp := decrease ht h le
  simp only [h0,Real.sqrt_sq he.le,mul_zero,sub_zero] at comp
  exact sub_le_iff_le_add.mp comp

theorem energy {x v f : ℝ → ℝ} {w r T : ℝ}
    (dx : ∀ t, HasDerivAt x (v t) t)
    (dv : ∀ t, HasDerivAt v (f t-w^2*x t) t)
    (x0 : x 0=0) (v0 : v 0=0) (ht : 0 ≤ T) (hr : 0 ≤ r)
    (hf : ∀ t ∈ Icc 0 T, |f t| ≤ r) :
    |v T| ≤ r*T ∧ |w*x T| ≤ r*T := by
  let b := v T^2+(w*x T)^2
  have p : 0 ≤ b := by unfold b; positivity
  have a : Real.sqrt b ≤ r*T := by
    by_contra! h
    let e := (Real.sqrt b-r*T)/2
    have he : 0 < e := by unfold e; linarith
    have upper := regular dx dv x0 v0 ht he hf
    have lower : Real.sqrt b ≤ Real.sqrt (b+e^2) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    change Real.sqrt (b+e^2) ≤ e+r*T at upper
    unfold e at upper lower
    linarith
  have cap : b ≤ (r*T)^2 := by
    simpa only [Real.sq_sqrt p] using pow_le_pow_left₀ (Real.sqrt_nonneg _) a 2
  unfold b at cap
  constructor <;> apply le_of_sq_le_sq _ (by positivity) <;> rw [sq_abs] <;>
    linarith [sq_nonneg (v T),sq_nonneg (w*x T)]

theorem displacement {x v f : ℝ → ℝ} {w r T : ℝ}
    (dx : ∀ t, HasDerivAt x (v t) t)
    (dv : ∀ t, HasDerivAt v (f t-w^2*x t) t)
    (x0 : x 0=0) (v0 : v 0=0) (ht : 0 ≤ T) (hr : 0 ≤ r) (hw : 0 < w)
    (hf : ∀ t ∈ Icc 0 T, |f t| ≤ r) :
    |x T| ≤ r*T*min (T/2) (1/w) := by
  have q : ∀ t ∈ Icc 0 T, |v t| ≤ r*t := fun t h =>
    (energy dx dv x0 v0 h.1 hr (fun s u => hf s ⟨u.1,u.2.trans h.2⟩)).1
  have d (t : ℝ) : HasDerivAt (fun u => r*u^2/2) (r*t) t := by
    convert (((hasDerivAt_id' t).pow 2).const_mul r).div_const 2 using 1
    ring
  rw [mul_min_of_nonneg _ _ (by positivity)]
  refine le_min ?_ ?_
  · have a := decrease ht (fun t => (dx t).sub (d t)) (fun t h =>
      sub_nonpos.mpr ((le_abs_self _).trans (q t h)))
    have b := decrease ht (fun t => (dx t).neg.sub (d t)) (fun t h =>
      sub_nonpos.mpr ((neg_le_abs _).trans (q t h)))
    simp only [Pi.sub_apply,Pi.neg_apply,x0] at a b
    rw [abs_le]
    constructor <;> nlinarith
  · have a := (energy dx dv x0 v0 ht hr hf).2
    rw [abs_mul,abs_of_pos hw,mul_comm] at a
    rw [← mul_div_assoc,mul_one,le_div_iff₀ hw]
    exact a

/-- A bootstrap estimate solely up to the first exit suffices. -/
theorem tube {z : ℝ → ℝ} {T pad d : ℝ} (hc : Continuous z)
    (zero : z 0 < pad) (strict : d < pad)
    (bound : ∀ t ∈ Icc 0 T, (∀ s ∈ Icc 0 t, z s ≤ pad) → z t ≤ d) :
    ∀ t ∈ Icc 0 T, z t ≤ d := by
  intro t ht
  apply bound t ht
  intro s hs
  by_contra! h
  obtain ⟨a,ha,e⟩ := intermediate_value_Icc hs.1 hc.continuousOn ⟨zero.le,h.le⟩
  obtain ⟨b,hb⟩ := (isCompact_Icc.inter_right (isClosed_eq hc (continuous_const (y:=pad)))).exists_isLeast
    (show (Icc 0 s ∩ {r | z r = pad}).Nonempty from ⟨a,ha,e⟩)
  have bm : b ∈ Icc 0 s ∧ z b=pad := hb.1
  have inside : ∀ u ∈ Icc 0 b, z u ≤ pad := by
    intro u hu
    by_contra! hg
    obtain ⟨c,hc',he⟩ := intermediate_value_Icc hu.1 hc.continuousOn ⟨zero.le,hg.le⟩
    have bc := hb.2 (show c ∈ Icc 0 s ∩ {r | z r=pad} from
      ⟨⟨hc'.1,hc'.2.trans (hu.2.trans bm.1.2)⟩,he⟩)
    rw [le_antisymm hu.2 (bc.trans hc'.2),bm.2] at hg
    exact lt_irrefl _ hg
  exact strict.not_ge (bm.2 ▸ bound b ⟨bm.1.1,bm.1.2.trans (hs.2.trans ht.2)⟩ inside)

/-- Cubic residual per Fourier term, independent of its sign. -/
theorem residual {P : ℝ} (h : 0<P) (x : ℝ) :
    |P*Real.sin (x/P)-x| ≤ |x|^3/(6*P^2) := by
  have eq : P*Real.sin (x/P)-x = -(P*(x/P-Real.sin (x/P))) := by field_simp; ring
  rw [eq,abs_neg,abs_mul,abs_of_pos h]
  apply (mul_le_mul_of_nonneg_left (Real.abs_sub_sin_le _) h.le).trans
  rw [abs_div,abs_of_pos h]
  apply le_of_eq
  field_simp

theorem potential {P : ℝ} (h : 0<P) (x : ℝ) :
    0 ≤ x^2 - 2*P^2*(1-Real.cos (x/P)) ∧
    x^2 - 2*P^2*(1-Real.cos (x/P)) ≤ x^4/(12*P^2) := by
  have a := mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x:=x/P)) (sq_nonneg P)
  have b := mul_le_mul_of_nonneg_left (Real.cos_le_one_sub_sq_div_two_add_pow_four (x/P))
    (sq_nonneg P)
  constructor
  · field_simp at a
    linarith
  · field_simp at b ⊢
    linarith

theorem readout {P x y a b d X Y : ℝ} (hp : 0 < P)
    (hx : |x| ≤ X) (hy : |y| ≤ Y) (ha : |a| ≤ X)
    (hd : |x-a| ≤ d) (he : |y-b| ≤ d) :
    |P^2*Real.sin (x/P)*Real.sin (y/P)-a*b| ≤
      (X+Y)*d + X*Y*(X^2+Y^2)/(6*P^2) := by
  have u : 0 ≤ X := (abs_nonneg _).trans hx
  have v : 0 ≤ Y := (abs_nonneg _).trans hy
  have s : |P*Real.sin (y/P)| ≤ Y := by
    rw [abs_mul,abs_of_pos hp]
    apply (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs hp.le).trans
    rwa [abs_div,abs_of_pos hp,mul_div_cancel₀ _ hp.ne']
  have a₁ : |P*Real.sin (x/P)-a| ≤ X^3/(6*P^2)+d := by
    apply (abs_sub_le _ x _).trans
    apply add_le_add _ hd
    exact (residual hp _).trans (by gcongr)
  have a₂ : |P*Real.sin (y/P)-b| ≤ Y^3/(6*P^2)+d := by
    apply (abs_sub_le _ y _).trans
    apply add_le_add _ he
    exact (residual hp _).trans (by gcongr)
  rw [show P^2*Real.sin (x/P)*Real.sin (y/P)-a*b=
     (P*Real.sin (x/P)-a)*(P*Real.sin (y/P))+a*(P*Real.sin (y/P)-b) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul a]
  apply (add_le_add (mul_le_mul a₁ s (abs_nonneg _) ((abs_nonneg _).trans a₁))
    (mul_le_mul ha a₂ (abs_nonneg _) u)).trans
  exact le_of_eq (by ring)

theorem moment (x y a b : ℝ) :
    a*(a*x+b*y)^3 = a^4*x^3+3*a^3*b*x^2*y+3*a^2*b^2*x*y^2+a*b^3*y^3 ∧
    (a*x+b*y)^4 = a^4*x^4+4*a^3*b*x^3*y+6*a^2*b^2*x^2*y^2+4*a*b^3*x*y^3+b^4*y^4 := by
  constructor <;> ring

/-- Algebra of the physical charges for the two periodic response functions.
The letters x,y are components of the gradient of the universal factor. -/
theorem charges (x y s d : ℝ) :
    d*y*(x+s*y)+d*x*(y+s*x)=d*(s*(x^2+y^2)+2*x*y) ∧
    |d*(s*(x^2+y^2)+2*x*y)| ≤ |d| * (|s|+1)*(x^2+y^2) := by
  refine ⟨by ring, ?_⟩
  rw [abs_mul, mul_assoc |d|]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (show 0 ≤ x^2+y^2 by positivity),add_mul,one_mul]
  gcongr
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x-y),sq_nonneg (x+y)]

theorem contrast (a b t h : ℝ) :
    (a+b*t) - ((a+b*(t-h))+(a+b*(t+h)))/2=0 := by ring

theorem separation {a b c r e : ℝ}
    (ha : |a-c| ≤ 2*e) (hb : |b-c| ≤ 2*e)
    (h : 4*e < r) : |a-b| < r := by
  have g := abs_sub_le a c b
  rw [abs_sub_comm b c] at hb
  linarith

/-- Transfer the same state enclosure to either component of ∇ ln A. -/
theorem gradient {P : ℝ} (hp : 0 < P) (x y : ℝ) :
    |P*Real.sin (x/P)*Real.cos (y/P)-x| ≤
      |x| *(|x|^2+3*|y|^2)/(6*P^2) := by
  have h : |Real.cos (y/P)-1| ≤ (y/P)^2/2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.cos_le_one _))]
    linarith [Real.one_sub_sq_div_two_le_cos (x:=y/P)]
  rw [show P*Real.sin (x/P)*Real.cos (y/P)-x =
        (P*Real.sin (x/P)-x)*Real.cos (y/P)+x*(Real.cos (y/P)-1) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul x]
  apply (add_le_add
    (mul_le_mul (residual hp x) (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left h (abs_nonneg _))).trans
  apply le_of_eq
  rw [sq_abs y]
  field_simp
  ring

/-- The two-by-two reference Hessian in a rational parametrisation. -/
theorem pair (s a b x y : ℝ) :
    (a+b*s^2)*(x-s*y)^2+2*s*(a-b)*(x-s*y)*(s*x+y)
      +(a*s^2+b)*(s*x+y)^2 = (1+s^2)^2*(a*x^2+b*y^2) ∧
    (x-s*y)*(s*x+y)=s*(x^2-y^2)+(1-s^2)*x*y := by
  constructor <;> ring

/-- Any positive exposure about its exact centroid cancels the first variation. -/
theorem centroid {ι : Type} (I : Finset ι) (w t f : ι → ℝ) (a b e : ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (h : ∑ i ∈ I, w i = 1)
    (hc : ∑ i ∈ I, w i*t i = 0)
    (hf : ∀ i ∈ I, |f i - (a+b*t i)| ≤ e) :
    |(∑ i ∈ I, w i*f i)-a| ≤ e := by
  have eq : (∑ i ∈ I, w i*(f i - (a+b*t i))) = (∑ i ∈ I, w i*f i)-a := by
    simp_rw [mul_sub,mul_add,show ∀ i, w i*(b*t i)=b*(w i*t i) from fun i => by ring]
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,h,hc]
    ring
  rw [← eq]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ I, w i*e := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul,abs_of_nonneg (hw i hi)]
      exact mul_le_mul_of_nonneg_left (hf i hi) (hw i hi)
    _ = e := by rw [← Finset.sum_mul,h,one_mul]

end EvolveLaw
