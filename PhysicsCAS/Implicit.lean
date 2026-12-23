module

public import PhysicsCAS.Tube

/-! Projective two-term mixtures on positive measurement boxes. -/
@[expose] public section
noncomputable section
namespace Implicit

def line (a b t : ℝ) := t*a+(1-t)*b

theorem normalize {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (x y : ℝ) :
    0 < c/(c+d) ∧ c/(c+d) < 1 ∧
    (c*x+d*y=1 ↔ line x y (c/(c+d))=1/(c+d)) := by
  have h : 0 < c+d := by positivity
  refine ⟨by positivity, (div_lt_one h).mpr (by linarith), ?_⟩
  unfold line
  have he : c/(c+d)*x+(1-c/(c+d))*y = (c*x+d*y)/(c+d) := by
    field_simp
    ring
  rw [he, div_left_inj₀ h.ne']

/-- Strict conflict at two endpoints removes the whole segment. -/
theorem cut {a b c d l r t : ℝ}
    (hl : line c d l < line a b l) (hr : line c d r < line a b r)
    (lo : l ≤ t) (hi : t ≤ r) : line c d t < line a b t := by
  rcases lo.eq_or_lt with he | ht
  · exact he ▸ hl
  unfold line at *
  apply lt_of_mul_lt_mul_left _ (sub_nonneg.mpr (lo.trans hi))
  linear_combination (r-t)*hl + (t-l)*hr

/-- Coefficient bounds occur at extreme ratios on each positive line. -/
theorem monotone {a b t u : ℝ} (hb : 0 ≤ b) (htu : t ≤ u)
    (ht : 0 < line a b t) (hu : 0 < line a b u) :
    t / line a b t ≤ u / line a b u := by
  rw [div_le_div_iff₀ ht hu]
  unfold line
  linear_combination b*htu

/-- The path connects actual sample points in one measurement box. -/
theorem crossing {f : ℝ → ℝ} {s : ℝ} (cont : ContinuousOn f (Set.Icc 0 1))
    (lo : f 0 ≤ s) (hi : s ≤ f 1) : ∃ t ∈ Set.Icc (0:ℝ) 1, f t=s :=
  intermediate_value_Icc (by norm_num) cont ⟨lo,hi⟩

/-- A common scale exists exactly when all directed pairs overlap. -/
theorem shared {ι : Type} [Nonempty ι] [Finite ι] (l u : ι → ℝ) :
    (∃ s, ∀ i, l i ≤ s ∧ s ≤ u i) ↔ ∀ i j, l i ≤ u j := by
  constructor
  · rintro ⟨s,h⟩ i j
    exact (h i).1.trans (h j).2
  · intro h
    let := Fintype.ofFinite ι
    obtain ⟨k,_,hm⟩ := Finset.exists_max_image Finset.univ l Finset.univ_nonempty
    exact ⟨l k, fun i => ⟨hm i (Finset.mem_univ i), h k i⟩⟩

theorem calibrated {g h : ℝ} (hg : 0 < g) (hh : 0 < h) (a w : ℝ) :
    (1-a)/h+a*h=w ↔ w*(g*h)=(1-a)*g+(a/g)*(g*h)^2 := by
  field_simp
  constructor
  · intro he
    linear_combination -he
  · intro he
    linear_combination -he

/-- The Newtonian normalization of y² = A x + B xy sets B=1.
After division by x, an observation bounds A by its opposite corners. -/
theorem corners {x y a xl xu yl yu : ℝ}
    (hxl : 0 < xl) (hyl : 0 < yl) (ha : 0 ≤ a)
    (hx : xl ≤ x) (hu : x ≤ xu) (hy : yl ≤ y) (hv : y ≤ yu)
    (eq : y^2=a*x+x*y) :
    yl*(yl/xu-1) ≤ a ∧ a ≤ yu*(yu/xl-1) := by
  have xp := hxl.trans_le hx
  have yp := hyl.trans_le hy
  have val : y*(y/x-1)=a := by
    field_simp
    linear_combination eq
  have pos : 0 ≤ y/x-1 := nonneg_of_mul_nonneg_right (val.symm ▸ ha) yp
  rw [← val]
  constructor
  · exact (mul_le_mul_of_nonneg_left (sub_le_sub (div_le_div₀ yp.le hy xp hu) le_rfl) hyl.le).trans (mul_le_mul_of_nonneg_right hy pos)
  · have h : y/x-1 ≤ yu/xl-1 := sub_le_sub (div_le_div₀ (yp.trans_le hv).le hv hxl hx) le_rfl
    exact mul_le_mul hv h pos (yp.trans_le hv).le

/-- Existence of a point in one reported error box, in fixed units. -/
def Agrees (xl xu yl yu a : ℝ) : Prop :=
  ∃ x y : ℝ, xl ≤ x ∧ x ≤ xu ∧ yl ≤ y ∧ y ≤ yu ∧ y^2=a*x+x*y

theorem incompatible {l u m n p q r s : ℝ}
    (hl : 0 < l) (hm : 0 < m) (hp : 0 < p) (hr : 0 < r)
    (gap : s*(s/p-1) < m*(m/u-1)) :
    ∀ a : ℝ, 0 ≤ a → Agrees l u m n a → Agrees p q r s a → False := by
  rintro a ha ⟨_,_,h₁,h₂,h₃,h₄,he⟩ ⟨_,_,h₅,h₆,h₇,h₈,hf⟩
  exact gap.not_ge ((corners hl hm ha h₁ h₂ h₃ h₄ he).1.trans
    (corners hp hr ha h₅ h₆ h₇ h₈ hf).2)

theorem reaches {xl xu yl yu a : ℝ} (hx : xl ≤ xu) (hy : yl ≤ yu)
    (lo : yl^2 ≤ a*xu+xu*yl) (hi : a*xl+xl*yu ≤ yu^2) : Agrees xl xu yl yu a := by
  let x := fun t : ℝ => xu-t*(xu-xl)
  let y := fun t : ℝ => yl+t*(yu-yl)
  let F := fun t : ℝ => (y t)^2-(a*x t+x t*y t)
  have cont : ContinuousOn F (Set.Icc 0 1) := by
    unfold F x y
    fun_prop
  have left : F 0 ≤ 0 := by simpa [F,x,y] using sub_nonpos.mpr lo
  have right : 0 ≤ F 1 := by simpa [F,x,y] using sub_nonneg.mpr hi
  obtain ⟨t,⟨ht,ht'⟩,eq⟩ := crossing cont left right
  refine ⟨x t,y t,?_,?_,?_,?_,sub_eq_zero.mp eq⟩
  · unfold x
    nlinarith
  · unfold x
    nlinarith
  · unfold y
    nlinarith
  · unfold y
    nlinarith

/-- A slope of one at infinity and one half near zero give
    relative exponent vectors (p,-p) and (r,-2r). The hypotheses
    are the dominant-power conditions, after division by the isolated term. -/
theorem exponents (a b c d : ℤ)
    (h : a+b=0) (l : 0<2*a+b) (s : c+d<0) (t : 2*c+d=0) :
    0<a ∧ b= -a ∧ 0<c ∧ d= -2*c := by omega

def Fits (p r : ℕ) (xl xu yl yu c : ℝ) : Prop :=
  ∃ x y : ℝ, xl ≤ x ∧ x ≤ xu ∧ yl ≤ y ∧ y ≤ yu ∧
    c=(y^2/x)^r*(1-(x/y)^p)

theorem simple {xl xu yl yu c : ℝ} (hl : 0 < xl) (hm : 0 < yl)
    (fit : Fits 1 1 xl xu yl yu c) : Agrees xl xu yl yu c := by
  obtain ⟨x,y,hx,hu,hy,hv,rfl⟩ := fit
  have : 0 < x := hl.trans_le hx
  have : 0 < y := hm.trans_le hy
  refine ⟨x,y,hx,hu,hy,hv,?_⟩
  field_simp
  ring

/-- One verified strict gap cuts every higher pair, with no degree cap. -/
theorem tail {p r i j : ℕ} {l u v z a b d e c : ℝ}
    (hp : i ≤ p) (hr : j ≤ r)
    (hl : 0 < l) (hv : 0 < v) (ha : 0 < a) (hd : 0 < d)
    (hb : 0 < b) (hz : 0 < z) (ht : b/d ≤ 1)
    (hs : z^2/l ≤ d^2/b)
    (gap : (z^2/l)^j < (d^2/b)^j*(1-(b/d)^i))
    (ref : Fits p r l u v z c)
    (other : Fits p r a b d e c) : False := by
  obtain ⟨x,y,lx,_,vy,yz,eq⟩ := ref
  obtain ⟨X,Y,aX,Xb,dY,_,eq'⟩ := other
  have hx := hl.trans_le lx
  have hy := hv.trans_le vy
  have hX := ha.trans_le aX
  have hY := hd.trans_le dY
  have h0 : 0 < z^2/l := by positivity
  have lim : c ≤ (z^2/l)^r := by
    rw [eq]
    apply le_trans (mul_le_of_le_one_right (by positivity)
      (sub_le_self _ (show 0 ≤ (x/y)^p by positivity)))
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div₀ (sq_nonneg _) (by gcongr) hl lx) r
  have top : X/Y ≤ b/d := div_le_div₀ hb.le Xb hd dY
  have shrink : (X/Y)^p ≤ (b/d)^i :=
    (pow_le_pow_left₀ (by positivity) top p).trans (pow_le_pow_of_le_one
      (by positivity) ht hp)
  have h1 : (b/d)^i ≤ 1 := pow_le_one₀ (by positivity) ht
  have bot : d^2/b ≤ Y^2/X := div_le_div₀ (sq_nonneg _) (by gcongr) hX Xb
  have low : (d^2/b)^r*(1-(b/d)^i) ≤ c := by
    rw [eq']
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) bot r)
      (sub_le_sub le_rfl shrink) (sub_nonneg.mpr h1) (by positivity)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [pow_add] at low lim
  have step := mul_lt_mul_of_pos_right gap (pow_pos h0 k)
  have next := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0.le hs k)
    (le_trans (by positivity) gap.le)
  rw [mul_right_comm ((d^2/b)^j)] at low
  exact (step.trans_le next).not_ge (low.trans lim)

end Implicit
