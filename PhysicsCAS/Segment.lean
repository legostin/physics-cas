module

public import PhysicsCAS.Evolve

/-! Separating two continuous families of initial data in the presence of drift. -/
@[expose] public section
noncomputable section
namespace SegmentLaw
open Set
set_option maxHeartbeats 1500000

theorem product (x y a b t : ℝ) :
    ((1-t)*x+t*a)*((1-t)*y+t*b) =
      (1-t)*x*y+t*a*b-t*(1-t)*(a-x)*(b-y) := by ring

def form (a b c x y : ℝ) := a*x^2+b*y^2+c*x*y

theorem chord (a b c x y z w t : ℝ) :
    form a b c ((1-t)*x+t*z) ((1-t)*y+t*w) =
    (1-t)*form a b c x y+t*form a b c z w-t*(1-t)*form a b c (z-x) (w-y) := by
  unfold form
  ring

theorem envelope {x y t r : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hx : |x| ≤ r) (hy : |y| ≤ r) :
    |(1-t)*x+t*y| ≤ r := by
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul t,abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)]
  apply (add_le_add (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left hy ht.1)).trans
  exact le_of_eq (by ring)

theorem tangent {t : ℝ} (k : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    0 ≤ t*(1-t) ∧ t*(1-t) ≤ (1-2*k)*t+k^2 := by
  exact ⟨mul_nonneg ht.1 (sub_nonneg.mpr ht.2), by nlinarith [sq_nonneg (t-k)]⟩

theorem transfer {a b x y t d e v : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1)
    (hx : a+e+d ≤ x ∧ x ≤ b-e-d)
    (hy : a+e+d ≤ y ∧ y ≤ b-e-d)
    (he : |v-((1-t)*x+t*y)| ≤ e+d) : a ≤ v ∧ v ≤ b := by
  have h₁ := mul_le_mul_of_nonneg_left hx.1 (sub_nonneg.mpr ht.2)
  have h₂ := mul_le_mul_of_nonneg_left hy.1 ht.1
  have h₃ := mul_le_mul_of_nonneg_left hx.2 (sub_nonneg.mpr ht.2)
  have h₄ := mul_le_mul_of_nonneg_left hy.2 ht.1
  rw [abs_le] at he
  constructor <;> linarith

/-- The halfspaces used to lift a scalar parameter cannot remove a true signal. -/
theorem support {t x y d a b e : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hx : a ≤ x) (hy : b ≤ y) (hd : d ≤ e) :
    a+(b-a)*t-e*(t*(1-t)) ≤ (1-t)*x+t*y-t*(1-t)*d := by
  linarith [mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left hy ht.1,mul_le_mul_of_nonneg_left hd (tangent 0 ht).1]

/-- Extremum certificate. The two endpoints, or an interior vertex. -/
theorem minimum {a b c l t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (ends : l ≤ a ∧ l ≤ b)
    (branches : 0 ≤ c ∨ 0 ≤ b-a+c ∨ b-a-c ≤ 0 ∨
       (c < 0 ∧ ∃ u, b-a+c = 2*c*u ∧ l ≤ (1-u)*a+u*b+u*(1-u)*c)) :
    l ≤ (1-t)*a+t*b+t*(1-t)*c := by
  rcases branches with h|h|h|⟨h,u,q,e⟩
  · linarith [mul_le_mul_of_nonneg_left ends.1 (sub_nonneg.mpr ht.2),
      mul_le_mul_of_nonneg_left ends.2 ht.1, mul_nonneg (tangent 0 ht).1 h]
  · by_cases hc : c ≤ 0
    · linarith [ends.1,mul_nonneg ht.1 h,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) hc]
    · linarith [mul_le_mul_of_nonneg_left ends.1 (sub_nonneg.mpr ht.2),
        mul_le_mul_of_nonneg_left ends.2 ht.1, mul_nonneg (tangent 0 ht).1 (le_of_not_ge hc)]
  · by_cases hc : c ≤ 0
    · linarith [ends.2,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) h,
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (1-t)) hc]
    · linarith [mul_le_mul_of_nonneg_left ends.1 (sub_nonneg.mpr ht.2),
        mul_le_mul_of_nonneg_left ends.2 ht.1,mul_nonneg (tangent 0 ht).1 (le_of_not_ge hc)]
  · linarith [congrArg (fun z : ℝ => z*(t-u)) q,
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (t-u)) h.le]

/-- The *inner* interval of endpoint enclosures supplies attained values. -/
theorem crossing {f : ℝ → ℝ} {a b x : ℝ}
    (hc : ContinuousOn f (Icc 0 1)) (h₀ : f 0 ≤ a) (h₁ : b ≤ f 1)
    (hx : x ∈ Icc a b) : ∃ t ∈ Icc (0:ℝ) 1, f t=x :=
  intermediate_value_Icc (by norm_num: (0:ℝ) ≤ 1) hc ⟨h₀.trans hx.1,hx.2.trans h₁⟩

/-- Equality of one contrast is enough to match a whole triple up to drift. -/
theorem affine {a b c x y z : ℝ} (e : b-(a+c)/2=y-(x+z)/2) :
    ∃ u v, a=x+u-v ∧ b=y+u ∧ c=z+u+v := by
  refine ⟨b-y,(c-z-a+x)/2,?_⟩
  constructor
  · linarith
  constructor <;> linarith

theorem bias {ι : Type} (I : Finset ι) (w t x : ι → ℝ) (a b : ℝ)
    (hw : ∑ i ∈ I, w i = 0) (ht : ∑ i ∈ I, w i*t i=0) :
    (∑ i ∈ I, w i*(x i+a+b*t i)) = ∑ i ∈ I, w i*x i := by
  simp_rw [mul_add,show ∀ i, w i*(b*t i)=b*(w i*t i) from fun i => by ring]
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,hw,ht]
  ring

theorem noise {ι : Type} (I : Finset ι) (w e d : ι → ℝ) (r : ℝ)
    (h : ∀ i ∈ I, |e i| ≤ r*d i) :
    |∑ i ∈ I, w i*e i| ≤ r * ∑ i ∈ I, |w i| * d i := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)

theorem separate {x y z l h d : ℝ} (hx : l ≤ x) (hy : y ≤ h)
    (he : |x-z| ≤ d) (hf : |y-z| ≤ d)
    (gap : 2*d < l-h) : False := by
  rw [abs_le] at he hf
  linarith

theorem hide {x y r : ℝ} (h : |x-y| ≤ 2*r) :
    ∃ z, |x-z| ≤ r ∧ |y-z| ≤ r := by
  rw [abs_le] at h
  refine ⟨(x+y)/2, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith

theorem second {x v y w : ℝ → ℝ} (a b c r s t : ℝ)
    (hx : HasDerivAt x (v t) t) (hy : HasDerivAt y (w t) t)
    (hv : HasDerivAt v (-(r^2)*x t) t) (hw : HasDerivAt w (-(s^2)*y t) t) :
    HasDerivAt (fun u => 2*a*x u*v u+2*b*y u*w u+c*(x u*w u+y u*v u))
      (2*a*(v t^2-r^2*x t^2)+2*b*(w t^2-s^2*y t^2)+
        c*(2*v t*w t-(r^2+s^2)*x t*y t)) t := by
  convert ((((hx.const_mul (2*a)).mul hv).add ((hy.const_mul (2*b)).mul hw)).add
    (((hx.mul hw).add (hy.mul hv)).const_mul c)) using 1
  ring

end SegmentLaw
