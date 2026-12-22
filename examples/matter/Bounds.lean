import PhysicsCAS

namespace Matter
open Finset

/-- Eq. (20) and Eq. (21) of Bernus et al., evaluated at t = Z/A.
    The shift leaves the charge unchanged for any proton fraction. -/
theorem invariant (t d m g r : ℝ) :
    (g - 187/10000*r) + 17/10000*(1 - 2*t)*(d + 11*r) + 55/100000*t*(m + 68*r) =
    g + 17/10000*(1 - 2*t)*d + 55/100000*t*m := by
  ring

/-- At two sources, the contrast of responses is a sum of squares.
    The second conclusion is important on the boundary of this cone. -/
theorem contrast {ι : Type} (s : Finset ι) (x y a b : ι → ℝ) (h k : ℝ)
    (law : ∀ i ∈ s, b i - a i = h * x i + k * y i) :
    0 < h * ((∑ i ∈ s, x i * b i) - (∑ i ∈ s, x i * a i)) +
        k * ((∑ i ∈ s, y i * b i) - (∑ i ∈ s, y i * a i)) ∨
    (∀ i ∈ s, b i = a i) := by
  have eq : h * ((∑ i ∈ s, x i * b i) - (∑ i ∈ s, x i * a i)) +
        k * ((∑ i ∈ s, y i * b i) - (∑ i ∈ s, y i * a i))
        = ∑ i ∈ s, (b i - a i)^2 := by
    rw [← sum_sub_distrib, ← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro i hi
    linear_combination (a i - b i) * law i hi
  rw [eq]
  have hn : ∀ i ∈ s, 0 ≤ (b i - a i)^2 := fun _ _ => sq_nonneg _
  rcases (sum_nonneg hn).eq_or_lt with hzero | hpos
  · right
    intro i hi
    have hh := (sum_eq_zero_iff_of_nonneg hn).mp hzero.symm i hi
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hh)
  · exact Or.inl hpos

/-- Three experimental strips, in the same units and order as solar.toml.
    There are no clock readings or source-ratio bounds in these premises. -/
def Fall (x y u v : ℝ) : Prop :=
    (-91/10 ≤ -33/10*x - 19/10*y ∧ -33/10*x - 19/10*y ≤ 61/10) ∧
    (-330 ≤ -178/25*x - 773/500*y ∧ -178/25*x - 773/500*y ≤ 390) ∧
    (-210 ≤ -513/100*u - 493/500*v ∧ -513/100*u - 493/500*v ≤ 210)

theorem single (x y a b : ℝ)
    (law : b - a = -89/2500*x - 333/250000*y)
    (data : Fall (x*a) (y*a) (x*b) (y*b)) :
    -(y*b) < 186900000/706711 := by
  rcases data with ⟨⟨h1,h2⟩,⟨h3,h4⟩,h5,h6⟩
  by_contra! high
  have hs : y*b < 0 := by linarith
  have hd : y*(b-a) < 0 := by linarith
  have hp := mul_pos_of_neg_of_neg hs hd
  have hc : 0 < b*(b-a) := by
    by_contra! hn
    have h := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg y) hn
    linarith
  have hz : 0 < -89/2500*(x*b) - 333/250000*(y*b) := by
    rw [show -89/2500*(x*b) - 333/250000*(y*b) = b*(b-a) by
      linear_combination -b * law]
    exact hc
  linarith

theorem many {ι : Type} (s : Finset ι) (x y a b : ι → ℝ)
    (law : ∀ i ∈ s, b i - a i = -89/2500*x i + (-333/250000)*y i)
    (data : Fall (∑ i ∈ s, x i * a i) (∑ i ∈ s, y i * a i)
                 (∑ i ∈ s, x i * b i) (∑ i ∈ s, y i * b i)) :
    -(∑ i ∈ s, y i * b i) < 21435778721460/29774441141 := by
  rcases data with ⟨⟨h1,h2⟩,⟨h3,h4⟩,h5,h6⟩
  rcases contrast s x y a b (-89/2500) (-333/250000) law with hp | heq
  · linarith
  · rw [sum_congr rfl (fun i hi => congrArg (fun r => y i * r) (heq i hi))]
    linarith

end Matter
#print axioms Matter.invariant
#print axioms Matter.contrast
#print axioms Matter.single
#print axioms Matter.many
