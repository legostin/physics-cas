module

public import PhysicsCAS.Campaign

/-! Mixtures and linear experiments on two families of signed response rays. -/
@[expose] public section
noncomputable section
namespace AssayLaw

variable {n m : ℕ}

def mix (a x : Fin n → ℝ) : ℝ := ∑ i, a i * x i

def Body (a : Fin n → ℝ) : Prop := (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1

theorem band {a x : Fin n → ℝ} (ha : Body a) {l u : ℝ} (hx : ∀ i, l ≤ x i ∧ x i ≤ u) :
    l ≤ mix a x ∧ mix a x ≤ u := by
  constructor
  · calc
      l = ∑ i, a i * l := by rw [← Finset.sum_mul, ha.2, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i).1 (ha.1 i)
  · calc
      mix a x ≤ ∑ i, a i * u :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i).2 (ha.1 i)
      _ = u := by rw [← Finset.sum_mul, ha.2, one_mul]

/-- The margin is valid throughout a box given as convex combinations of vertices. -/
theorem vertices (p v r : Fin m → ℝ) (hp : ∀ j, 0 ≤ p j)
    (M : ℝ) (h : ∀ j, M*r j ≤ v j) : M*mix p r ≤ mix p v := by
  unfold mix
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h j) (hp j)

/-- No motion or phase constraint on the shared input. -/
theorem factor (p f : Fin n → ℝ) (D Q a : ℝ) :
    mix p (fun i => (Q*D-a)*f i) = (Q*D-a)*mix p f := by
  unfold mix
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem cancel {A q r : ℝ} (h : A*r ≠ 0) : A*q/(A*r)=q/r := by
  have hA : A ≠ 0 := left_ne_zero_of_mul h
  exact mul_div_mul_left q r hA

theorem sameSign {A r q : ℝ} (hA : A ≠ 0) (hr : 0 < r) (hq : 0 < q) :
    0 < A*r*(A*q) := by
  rw [show A*r*(A*q)=A^2*r*q by ring]
  exact mul_pos (mul_pos (sq_pos_of_ne_zero hA) hr) hq

theorem opposite {A r q : ℝ} (hA : A ≠ 0) (hr : 0 < r) (hq : q < 0) :
    A*r*(A*q) < 0 := by
  simpa [mul_neg] using (show -(A*r*(A*(-q))) < 0 from
    neg_neg_of_pos (sameSign hA hr (neg_pos.mpr hq)))

theorem drift {q l u t x y z s b : ℝ} (h : t = (1-s)*l + s*u) (a : ℝ) :
    (a + b*t + q*y) - (1-s)*(a + b*l + q*x) - s*(a + b*u + q*z)
    = q*(y - (1-s)*x - s*z) := by rw [h]; ring

theorem share {u v a b : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : 1 ≤ a) (hb : 1 ≤ b) : u + v ≤ a*u + b*v := by
  exact add_le_add (le_mul_of_one_le_left hu ha) (le_mul_of_one_le_left hv hb)

theorem commute (a : Fin n → ℝ) (p : Fin m → ℝ) (v : Fin m → Fin n → ℝ) :
    mix p (fun j => mix a (v j)) = mix a (fun i => mix p (fun j => v j i)) := by
  unfold mix
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

/-- Universal bound for all pairs of mixtures, from prices on signed rows. -/
theorem dual {a b : Fin n → ℝ} (ha : Body a) (hb : Body b)
    (p t : Fin m → ℝ) (v : Fin m → Fin n → ℝ) (hp : ∀ j, 0 ≤ p j)
    (h : ∀ j, t j ≤ mix a (v j) - mix b (v j))
    {l u : ℝ} (hband : ∀ i, l ≤ mix p (fun j => v j i) ∧ mix p (fun j => v j i) ≤ u) :
    mix p t ≤ u-l := by
  calc
    mix p t ≤ mix p (fun j => mix a (v j)) - mix p (fun j => mix b (v j)) := by
      unfold mix
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (h j) (hp j)
    _ ≤ _ := by
      rw [commute, commute b]
      exact sub_le_sub (band ha hband).2 (band hb hband).1

/-- Normalizing the minimax problem introduces the factor 1/(1-k). -/
theorem rescale {s k : ℝ} (hs : 0 ≤ s) (hk : k < 1) : s/(1+s) = k → s = k/(1-k) := by
  intro h
  rw [div_eq_iff (by linarith : 1+s ≠ 0)] at h
  rw [eq_div_iff (by linarith : 1-k ≠ 0)]
  linarith

theorem center {l u x : ℝ} (hl : l ≤ x) (hu : x ≤ u) :
    |(l+u)/2-x| ≤ (u-l)/2 := by rw [abs_le]; constructor <;> linarith

theorem disguise {a b x y d h : ℝ} (hs : a+b=1) (hd : d=h-(b*y-a*x)) :
    b*(y+d) - a*(x-d) = h := by
  calc
    _ = b*y-a*x + (a+b)*d := by ring
    _ = h := by rw [hs, one_mul, hd]; ring

theorem identical {a b x y : Fin n → ℝ} (ha : Body a) (hb : Body b)
    {g h d : ℝ} (he : ∀ i, g*x i - h*y i = d) :
    g*(mix a x - mix b x) = h*(mix a y - mix b y) := by
  have p : ∀ z : Fin n → ℝ, Body z → g*mix z x - h*mix z y = d := by
    intro z hz
    unfold mix
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc
      _ = ∑ i, z i*d := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← he i]
        ring
      _ = _ := by rw [← Finset.sum_mul, hz.2, one_mul]
  linarith [p a ha, p b hb]

theorem chargeError {a b x y : Fin n → ℝ} (ha : Body a) (hb : Body b)
    {e : ℝ} (h : ∀ i, |x i-y i| ≤ e) :
    |(mix a x - mix b x) - (mix a y - mix b y)| ≤ 2*e := by
  have bound : ∀ z : Fin n → ℝ, Body z → |mix z x - mix z y| ≤ e := by
    intro z hz
    have u := band hz (x := fun i => x i - y i) (fun i => abs_le.mp (h i))
    rw [abs_le]
    simpa only [mix,mul_sub,Finset.sum_sub_distrib] using u
  have h1 := abs_le.mp (bound a ha)
  have h2 := abs_le.mp (bound b hb)
  rw [abs_le]
  constructor <;> linarith

theorem massError {a b x : Fin n → ℝ} (ha : Body a) (hb : Body b)
    {l u t : ℝ} (hx : ∀ i, l ≤ x i ∧ x i ≤ u) (hu : l ≤ u)
    (h : ∑ i, |a i - b i| ≤ 2*t) :
    |mix a x - mix b x| ≤ t*(u-l) := by
  let y := fun i => x i-(l+u)/2
  have h0 : ∀ z : Fin n → ℝ, Body z → mix z y = mix z x - (l+u)/2 := by
    intro z hz
    simp only [mix,y,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hz.2,one_mul]
  rw [show mix a x - mix b x = mix a y - mix b y by rw [h0 a ha,h0 b hb]; ring]
  unfold mix
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i, |a i-b i| * ((u-l)/2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← sub_mul, abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      change |x i-(l+u)/2| ≤ _
      rw [abs_sub_comm]
      exact center (hx i).1 (hx i).2
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      linarith [mul_le_mul_of_nonneg_right h (show 0 ≤ (u-l)/2 by linarith)]

/-- Each affine coefficient chooses the endpoint separately. -/
theorem affine {x y v : Fin m → ℝ} {k : ℝ}
    (hy : 0 ≤ k + mix v y)
    (h : ∀ j, v j * y j ≤ v j * x j) : 0 ≤ k + mix v x :=
  hy.trans (add_le_add le_rfl (Finset.sum_le_sum fun i _ => h i))

theorem endpoint {a l u t : ℝ} (hl : l ≤ t) (hu : t ≤ u) :
    min (a*l) (a*u) ≤ a*t := by
  rcases le_total 0 a with h|h
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hl h)
  · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_left hu h)

/-- Two differently scaled cones with slopes u and v, both nonnegative. -/
theorem rays {u v a b e : ℝ} (hu : 0 ≤ u) (h : u ≤ v)
    (hb : 1 ≤ b) (hr : a-b ≤ e) (hs : b*v-a*u ≤ e) :
    (v-u)/(1+u) ≤ e := by
  rw [div_le_iff₀ (by linarith : 0 < 1+u)]
  linarith only [mul_le_mul_of_nonneg_right hr hu, hs,
    mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr h)]

theorem crossing {u v a b : ℝ} (hu : u ≤ 0) (hv : 0 ≤ v)
    (ha : 1 ≤ a) (hb : 1 ≤ b) : v-u ≤ b*v-a*u := by
  linarith [mul_le_mul_of_nonneg_right hb hv, mul_le_mul_of_nonpos_right ha hu]

theorem orient {q y e : ℝ} (h : |q-y| ≤ e) (h' : e < |q|) :
    (0 < q ∧ 0 < y) ∨ (q < 0 ∧ y < 0) := by
  rcases le_total 0 q with t|t
  · rw [abs_of_nonneg t] at h'
    left
    constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]
  · rw [abs_of_nonpos t] at h'
    right
    constructor <;> linarith [(abs_le.mp h).1, (abs_le.mp h).2]

/-- Prices proving a lower bound on the common expansion of measured bands. -/
theorem exclude (p b a : Fin m → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hs : (∑ j, p j) ≤ 1) {e : ℝ} (he : 0 ≤ e)
    (h : ∀ j, b j ≤ a j + e) (hz : mix p a ≤ 0) :
    mix p b ≤ e := by
  calc
    mix p b ≤ ∑ j, p j * (a j + e) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hp j)
    _ ≤ _ := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      unfold mix at hz
      linarith [mul_le_mul_of_nonneg_right hs he]

end AssayLaw
