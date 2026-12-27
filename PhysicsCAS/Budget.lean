module

public import PhysicsCAS.Sweep
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! From oscillator energy to necessary inequalities for irregular clock comparisons. -/
@[expose] public section
noncomputable section
namespace BudgetLaw

/-- Uniform curvature controls deviation from the secant regardless of an affine background. -/
theorem secant {f d a : ℝ → ℝ} {l m r B : ℝ}
    (df : ∀ t, HasDerivAt f (d t) t) (dd : ∀ t, HasDerivAt d (a t) t)
    (ha : ∀ t, -B ≤ a t) (hl : l < m) (hr : m < r) :
    2*((r-m)*(f m-f l)+(m-l)*(f m-f r)) ≤ B*(r-l)*(m-l)*(r-m) := by
  let g := fun t => f t + B/2*t*t
  let v := fun t => d t + B*t
  have dg : ∀ t, HasDerivAt g (v t) t := by
    intro t
    have h := (df t).add (((hasDerivAt_id' t).const_mul (B/2)).mul (hasDerivAt_id' t))
    convert h using 1
    dsimp [v]
    ring
  have dv : ∀ t, HasDerivAt v (a t+B) t := by
    intro t
    convert (dd t).add ((hasDerivAt_id' t).const_mul B) using 1
    ring
  have cv : ConvexOn ℝ Set.univ g := by
    exact convexOn_of_hasDerivWithinAt2_nonneg (f' := v) (f'' := fun t => a t+B)
      convex_univ (fun t _ => (dg t).continuousAt.continuousWithinAt)
      (fun t _ => (dg t).hasDerivWithinAt) (fun t _ => (dv t).hasDerivWithinAt)
      (fun t _ => by linarith [ha t])
  have den : 0 < r-l := sub_pos.mpr (hl.trans hr)
  have u : 0 ≤ (r-m)/(r-l) := div_nonneg (sub_nonneg.mpr hr.le) den.le
  have w : 0 ≤ (m-l)/(r-l) := div_nonneg (sub_nonneg.mpr hl.le) den.le
  have s : (r-m)/(r-l) + (m-l)/(r-l) = 1 := by field_simp; ring
  have e : (r-m)/(r-l)*l + (m-l)/(r-l)*r = m := by field_simp; ring
  have z := cv.2 (x := l) (y := r) trivial trivial u w s
  simp only [smul_eq_mul, e] at z
  dsimp [g] at z
  field_simp at z
  linarith only [z]

def excess (B A C l m r : ℝ) : ℝ :=
    2*((r-m)*A+(m-l)*C)-B*(r-l)*(m-l)*(r-m)

/-- Test a quadratic by its vertex or an endpoint with inward derivative. -/
def Test (p q s u v : ℝ) : Prop :=
  0 ≤ p ∧ ((0 ≤ p*u*u+q*u+s ∧ 0 ≤ 2*p*u+q) ∨
    (0 ≤ p*v*v+q*v+s ∧ 2*p*v+q ≤ 0) ∨ (0 < p ∧ q*q ≤ 4*p*s))

theorem quadratic {p q s u v t : ℝ}
    (h : Test p q s u v) (hl : u ≤ t) (hr : t ≤ v) :
    0 ≤ p*t*t+q*t+s := by
  obtain ⟨hp,h⟩ := h
  rcases h with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩
  · linarith only [ha, mul_nonneg hp (sq_nonneg (t-u)),
      mul_nonneg hb (sub_nonneg.mpr hl)]
  · linarith only [ha, mul_nonneg hp (sq_nonneg (t-v)),
      mul_nonneg_of_nonpos_of_nonpos hb (sub_nonpos.mpr hr)]
  · apply nonneg_of_mul_nonneg_right _ (show 0 < 4*p by positivity)
    linarith only [hb,sq_nonneg (2*p*t+q)]

def Ends (B A C l r u v : ℝ) : Prop :=
    Test (B*(r-l)) (2*(C-A)-B*(r-l)*(l+r)) (2*(r*A-l*C)+B*(r-l)*l*r) u v

theorem atEnds {B A C l r u v m : ℝ}
    (h : Ends B A C l r u v) (h₁ : u ≤ m) (h₂ : m ≤ v) :
    0 ≤ excess B A C l m r := by
  unfold excess
  linarith only [quadratic h h₁ h₂]

theorem fromLeft {B A C i j l m r : ℝ}
    (hb : 0 ≤ B) (hi : i ≤ l) (hj : l ≤ j) (hr : m ≤ r)
    (ci : 0 ≤ excess B A C i m r) (cj : 0 ≤ excess B A C j m r) :
    0 ≤ excess B A C l m r := by
  rcases (hi.trans hj).eq_or_lt with h|h
  · rwa [le_antisymm hi (by linarith)] at ci
  have hpos := mul_nonneg (mul_nonneg hb (sub_nonneg.mpr hr))
    (mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hj))
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr h)
  unfold excess at *
  linarith only [mul_nonneg (sub_nonneg.mpr h.le) hpos, mul_nonneg ci (sub_nonneg.mpr hj), mul_nonneg cj (sub_nonneg.mpr hi)]

theorem fromRight {B A C i j l m r : ℝ}
    (hb : 0 ≤ B) (hi : i ≤ r) (hj : r ≤ j) (hl : l ≤ m)
    (ci : 0 ≤ excess B A C l m i) (cj : 0 ≤ excess B A C l m j) :
    0 ≤ excess B A C l m r := by
  rcases (hi.trans hj).eq_or_lt with h|h
  · rwa [le_antisymm hi (by linarith)] at ci
  have hpos := mul_nonneg (mul_nonneg hb (sub_nonneg.mpr hl))
    (mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hj))
  apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr h)
  unfold excess at *
  linarith only [mul_nonneg (sub_nonneg.mpr h.le) hpos, mul_nonneg ci (sub_nonneg.mpr hj), mul_nonneg cj (sub_nonneg.mpr hi)]

def Box (B A C i j u v p q : ℝ) : Prop :=
    0 ≤ B ∧ j < u ∧ v < p ∧
    Ends B A C i p u v ∧ Ends B A C i q u v ∧
    Ends B A C j p u v ∧ Ends B A C j q u v

/-- A certificate over three time intervals needs only four quadratic tests. -/
theorem box {B A C i j u v p q l m r : ℝ}
    (ok : Box B A C i j u v p q) (hl : i ≤ l ∧ l ≤ j)
    (hm : u ≤ m ∧ m ≤ v) (hr : p ≤ r ∧ r ≤ q) :
    0 ≤ excess B A C l m r := by
  obtain ⟨hb,sep₁,sep,a,b,c,d⟩ := ok
  apply fromLeft hb hl.1 hl.2 (by linarith [hr.1,hm.2])
  · apply fromRight hb hr.1 hr.2 (by linarith [hl.1,hl.2,hm.1])
    · exact atEnds a hm.1 hm.2
    · exact atEnds b hm.1 hm.2
  · apply fromRight hb hr.1 hr.2 (by linarith [hm.1])
    · exact atEnds c hm.1 hm.2
    · exact atEnds d hm.1 hm.2

theorem measured {f d a : ℝ → ℝ} {B A C i j u v p q l m r W : ℝ}
    (ok : Box B A C i j u v p q)
    (df : ∀ t, HasDerivAt f (d t) t) (dd : ∀ t, HasDerivAt d (a t) t)
    (ha : ∀ t, -W ≤ a t)
    (hl : i ≤ l ∧ l ≤ j) (hm : u ≤ m ∧ m ≤ v) (hr : p ≤ r ∧ r ≤ q)
    (hA : A ≤ f m - f l) (hC : C ≤ f m - f r) :
    B ≤ W := by
  have e := box ok hl hm hr
  have h₁ : l < m := lt_of_le_of_lt hl.2 (lt_of_lt_of_le ok.2.1 hm.1)
  have h₂ : m < r := lt_of_le_of_lt hm.2 (lt_of_lt_of_le ok.2.2.1 hr.1)
  have u := secant df dd ha h₁ h₂
  apply le_of_mul_le_mul_right _ (sub_pos.mpr h₂)
  apply le_of_mul_le_mul_right _ (sub_pos.mpr h₁)
  apply le_of_mul_le_mul_right _ (sub_pos.mpr (h₁.trans h₂))
  unfold excess at e
  linarith only [e, u, mul_le_mul_of_nonneg_left hA (sub_nonneg.mpr h₂.le),
      mul_le_mul_of_nonneg_left hC (sub_nonneg.mpr h₁.le)]

variable {ι : Type} [Fintype ι]

def pairing (H : ι → ι → ℝ) (x y : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, H i j * (x i * y j)

def norm2 (x : ι → ℝ) : ℝ := ∑ i, (x i)^2

def restoring (s x : ι → ℝ) (i : ι) : ℝ := s i * x i

def stored (s x : ι → ℝ) : ℝ := ∑ i, s i * (x i)^2

/-- A bilinear operator norm bound without choosing a coordinate basis for the clocks. -/
def Bounded (H : ι → ι → ℝ) (L : ℝ) : Prop :=
    ∀ x y, 2 * |pairing H x y| ≤ L * (norm2 x + norm2 y)

theorem scaleLeft (H : ι → ι → ℝ) (x y : ι → ℝ) (u : ℝ) :
    pairing H (fun i => u*x i) y = u * pairing H x y := by
  simp only [pairing, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem scaleRight (H : ι → ι → ℝ) (x y : ι → ℝ) (u : ℝ) :
    pairing H x (fun i => u*y i) = u * pairing H x y := by
  simp only [pairing, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- s_i are squared frequencies. No assumption that H is diagonal in this basis. -/
theorem forceNorm {s : ι → ℝ} {a b : ℝ} (x : ι → ℝ)
    (bounds : ∀ i, a^2 ≤ s i ∧ s i ≤ b^2) :
    norm2 (fun i => a*b*x i) + norm2 (restoring s x) ≤ (a^2+b^2)*stored s x := by
  simp only [norm2, restoring, stored, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have h := bounds i
  linarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr h.1)
    (sub_nonneg.mpr h.2)) (sq_nonneg (x i))]

def factor (a b : ℝ) : ℝ := (a^2+b^2)/(2*a*b)

theorem one_le_factor {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 ≤ factor a b := by
  apply (le_div_iff₀ (by positivity : 0 < 2*a*b)).mpr
  linarith [sq_nonneg (a-b)]

theorem force {s : ι → ℝ} {a b L : ℝ} {H : ι → ι → ℝ}
    (x : ι → ℝ) (ha : 0 < a) (hb : 0 < b) (hL : 0 ≤ L)
    (bounds : ∀ i, a^2 ≤ s i ∧ s i ≤ b^2) (norm : Bounded H L) :
    |pairing H x (restoring s x)| ≤ factor a b * L * stored s x ∧
    |pairing H (restoring s x) x| ≤ factor a b * L * stored s x := by
  have h := mul_le_mul_of_nonneg_left (forceNorm x bounds) hL
  have u := norm (fun i => a*b*x i) (restoring s x)
  have v := norm (restoring s x) (fun i => a*b*x i)
  rw [scaleLeft, abs_mul, abs_of_pos (mul_pos ha hb)] at u
  rw [scaleRight, abs_mul, abs_of_pos (mul_pos ha hb)] at v
  unfold factor
  constructor <;> field_simp <;> linarith only [h,u,v]

def acceleration (H : ι → ι → ℝ) (s x v : ι → ℝ) : ℝ :=
    pairing H v v - (pairing H x (restoring s x)+pairing H (restoring s x) x)/2

theorem energy {s : ι → ℝ} {a b L : ℝ} {H : ι → ι → ℝ}
    (x v : ι → ℝ) (ha : 0 < a) (hb : 0 < b) (hL : 0 ≤ L)
    (bounds : ∀ i, a^2 ≤ s i ∧ s i ≤ b^2) (norm : Bounded H L) :
    |acceleration H s x v| ≤ factor a b * L * (norm2 v + stored s x) := by
  have ⟨p,q⟩ := force x ha hb hL bounds norm
  have k : |pairing H v v| ≤ L * norm2 v := by linarith only [norm v v]
  have hk : 0 ≤ L * norm2 v := le_trans (abs_nonneg _) k
  have h : L * norm2 v ≤ factor a b * (L * norm2 v) :=
    le_mul_of_one_le_left hk (one_le_factor ha hb)
  unfold acceleration
  refine (abs_sub _ _).trans ?_
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [p,q,h,k,abs_add_le (pairing H x (restoring s x)) (pairing H (restoring s x) x)]

theorem differentiate (H : ι → ι → ℝ) {x y : ℝ → ι → ℝ} {u w : ι → ℝ} {t : ℝ}
    (hx : ∀ i, HasDerivAt (fun z => x z i) (u i) t)
    (hy : ∀ i, HasDerivAt (fun z => y z i) (w i) t) :
    HasDerivAt (fun z => pairing H (x z) (y z))
      (pairing H u (y t) + pairing H (x t) w) t := by
  simp only [pairing, ← Finset.sum_add_distrib]
  apply HasDerivAt.fun_sum
  intro i _
  apply HasDerivAt.fun_sum
  intro j _
  convert ((hx i).mul (hy j)).const_mul (H i j) using 1
  ring

def reading (H : ι → ι → ℝ) (x : ℝ → ι → ℝ) (m d t : ℝ) : ℝ :=
    m + d*t + pairing H (x t) (x t)/2

def velocity (H : ι → ι → ℝ) (x v : ℝ → ι → ℝ) (d t : ℝ) : ℝ :=
    d + (pairing H (v t) (x t) + pairing H (x t) (v t))/2

theorem readingRate (H : ι → ι → ℝ) {x v : ℝ → ι → ℝ} (m d t : ℝ)
    (hx : ∀ i, HasDerivAt (fun z => x z i) (v t i) t) :
    HasDerivAt (reading H x m d) (velocity H x v d t) t := by
  have base := (hasDerivAt_const t m).add ((hasDerivAt_id' t).const_mul d)
  convert base.add ((differentiate H hx hx).div_const 2) using 1
  · rfl
  dsimp [velocity]
  ring

theorem oscillator (H : ι → ι → ℝ) {x v : ℝ → ι → ℝ} {s : ι → ℝ} (d t : ℝ)
    (hx : ∀ i, HasDerivAt (fun z => x z i) (v t i) t)
    (hv : ∀ i, HasDerivAt (fun z => v z i) (-s i*x t i) t) :
    HasDerivAt (velocity H x v d) (acceleration H s (x t) (v t)) t := by
  have hw : ∀ i, HasDerivAt (fun z => v z i) ((-1)*restoring s (x t) i) t := by
    intro i
    simpa [restoring] using hv i
  have k := ((differentiate H hw hx).add (differentiate H hx hw)).div_const 2
  convert (hasDerivAt_const t d).add k using 1
  · rfl
  unfold acceleration
  rw [scaleLeft,scaleRight]
  ring

/-- No choice of phases, amplitudes, affine baseline or measurement times
    inside these windows escapes the curvature budget. -/
theorem motion {x v : ℝ → ι → ℝ} {s : ι → ℝ} {a b L W : ℝ} {H : ι → ι → ℝ}
    {B A C i j u w p q l m r y d : ℝ} (cert : Box B A C i j u w p q)
    (hl : i ≤ l ∧ l ≤ j) (hm : u ≤ m ∧ m ≤ w) (hr : p ≤ r ∧ r ≤ q)
    (hA : A ≤ reading H x y d m - reading H x y d l)
    (hC : C ≤ reading H x y d m - reading H x y d r)
    (hx : ∀ t i, HasDerivAt (fun z => x z i) (v t i) t)
    (hv : ∀ t i, HasDerivAt (fun z => v z i) (-s i*x t i) t)
    (ha : 0 < a) (hb : 0 < b) (hL : 0 ≤ L)
    (bounds : ∀ i, a^2 ≤ s i ∧ s i ≤ b^2) (norm : Bounded H L)
    (budget : ∀ t, norm2 (v t) + stored s (x t) ≤ W) :
    B ≤ factor a b * L * W := by
  apply measured cert (fun t => readingRate H y d t (hx t))
    (fun t => oscillator H d t (hx t) (hv t)) _ hl hm hr hA hC
  intro t
  exact (abs_le.mp ((energy (x t) (v t) ha hb hL bounds norm).trans
    (mul_le_mul_of_nonneg_left (budget t)
      (mul_nonneg (le_trans zero_le_one (one_le_factor ha hb)) hL)))).1

/-- An independent collection of diagonal responses has no mass-ratio enhancement.
    Also covers potentials with |q V'(q)| ≤ 2 V(q) by using s_i x_i² = |q V'|. -/
theorem diagonal {e x v force potential : ι → ℝ} {L : ℝ}
    (hL : 0 ≤ L) (he : ∀ i, |e i| ≤ L)
    (hp : ∀ i, |x i * force i| ≤ 2 * potential i) :
    |∑ i, e i * ((v i)^2 - x i * force i)| ≤
      L * ∑ i, ((v i)^2 + 2*potential i) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  refine mul_le_mul (he i) ?_ (abs_nonneg _) hL
  exact (abs_sub _ _).trans (add_le_add (abs_le.mpr
    ⟨by linarith [sq_nonneg (v i)], le_rfl⟩) (hp i))

def mixed (i j : Fin 2) : ℝ := if i = j then 0 else 1

theorem mixedNorm : Bounded mixed 1 := by
  intro x y
  simp [pairing, mixed, norm2, Fin.sum_univ_two]
  rw [← abs_of_pos (show (0:ℝ) < 2 by norm_num), ← abs_mul]
  apply abs_le.mpr
  constructor
  · linarith only [sq_nonneg (x 0+y 1),sq_nonneg (x 1+y 0)]
  · linarith only [sq_nonneg (x 0-y 1),sq_nonneg (x 1-y 0)]

def mass (a b : ℝ) (i : Fin 2) := if i = 0 then a else b

def wave (a b t : ℝ) (i : Fin 2) :=
   mass b a i * Real.cos (mass a b i * t)

def speed (a b t : ℝ) (i : Fin 2) :=
   -mass b a i * mass a b i * Real.sin (mass a b i * t)

theorem waveRate (a b t : ℝ) (i : Fin 2) :
    HasDerivAt (fun z => wave a b z i) (speed a b t i) t := by
  have h := ((hasDerivAt_id' t).const_mul (mass a b i)).cos.const_mul (mass b a i)
  convert h using 1
  · rfl
  dsimp [speed]
  ring

theorem waveMotion (a b t : ℝ) (i : Fin 2) :
    HasDerivAt (fun z => speed a b z i) (-(mass a b i)^2*wave a b t i) t := by
  have h := ((hasDerivAt_id' t).const_mul (mass a b i)).sin.const_mul
    (-mass b a i * mass a b i)
  convert h using 1
  · rfl
  dsimp [wave]
  ring

theorem waveEnergy (a b t : ℝ) :
    norm2 (speed a b t) + stored (fun i => (mass a b i)^2) (wave a b t) = 2*a^2*b^2 := by
  simp [norm2, stored, speed, wave, mass, Fin.sum_univ_two]
  linear_combination a^2*b^2*(Real.sin_sq_add_cos_sq (a*t)) +
    a^2*b^2*(Real.sin_sq_add_cos_sq (b*t))

/-- Two real oscillators with equal energies attain the universal enhancement. -/
theorem sharp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |acceleration mixed (fun i => (mass a b i)^2) (wave a b 0) (speed a b 0)| =
       factor a b * 1 * (norm2 (speed a b 0) +
         stored (fun i => (mass a b i)^2) (wave a b 0)) := by
  rw [waveEnergy]
  have id : acceleration mixed (fun i => (mass a b i)^2) (wave a b 0) (speed a b 0)
      = -(a*b*(a^2+b^2)) := by
    simp [acceleration, pairing, mixed, speed, restoring, wave, mass, Fin.sum_univ_two]
    ring
  rw [id, abs_neg, abs_of_pos (by positivity)]
  unfold factor
  field_simp

open MirrorLaw

theorem localDiagonal : ∀ (r : Fin 3) (p : Fin 4),
    -(2 : ℤ) ≤ slope p ^ 2 - count p * track r ∧
    slope p ^ 2 - count p * track r ≤ 2 := by
  decide +kernel

theorem localMixed : ∀ (p q : Fin 4), -(1 : ℤ) ≤ slope p * slope q ∧ slope p * slope q ≤ 1 := by
  decide +kernel

variable {n : ℕ}

def wrapped (r : Fin n → Fin 3) (p : Fin n → Fin 4) (i j : Fin n) : ℝ :=
  if i = j then ((slope (p i) ^ 2 - count (p i) * track (r i) : ℤ) : ℝ)
  else ((slope (p i) * slope (p j) : ℤ) : ℝ)

def cap (i j : Fin n) : ℝ := 1 + if i = j then 1 else 0

theorem component (r : Fin n → Fin 3) (p : Fin n → Fin 4) (i j : Fin n) :
    |wrapped r p i j| ≤ cap i j := by
  apply abs_le.mpr
  unfold wrapped cap
  split_ifs
  · rw [show (1:ℝ)+1=2 by norm_num]
    exact_mod_cast localDiagonal (r i) (p i)
  · norm_num
    exact_mod_cast localMixed (p i) (p j)

theorem rowCap (i : Fin n) : ∑ j, cap i j = (n:ℝ)+1 := by
  simp [cap,Finset.sum_add_distrib]

theorem colCap (j : Fin n) : ∑ i, cap i j = (n:ℝ)+1 := by
  simp [cap,Finset.sum_add_distrib]

theorem uniform {H : Fin n → Fin n → ℝ}
    (h : ∀ i j, |H i j| ≤ cap i j) : Bounded H ((n:ℝ)+1) := by
  intro x y
  have e : ∀ i j, 2 * |H i j * (x i * y j)| ≤ cap i j * ((x i)^2 + (y j)^2) := by
    intro i j
    rw [abs_mul]
    have c := (abs_nonneg _).trans (h i j)
    have p : 2 * |x i * y j| ≤ (x i)^2 + (y j)^2 := by
      rw [← abs_of_pos (show (0:ℝ) < 2 by norm_num),← abs_mul]
      exact abs_le.mpr ⟨by linarith [sq_nonneg (x i + y j)],by linarith [sq_nonneg (x i - y j)]⟩
    linarith only [mul_le_mul_of_nonneg_left p c,
      mul_le_mul_of_nonneg_right (h i j) (abs_nonneg (x i*y j))]
  have u : 2 * |pairing H x y| ≤ ∑ i, ∑ j, cap i j * ((x i)^2 + (y j)^2) := by
    unfold pairing
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)) ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)) ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => e i j
  apply u.trans
  simp only [mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => cap i j * (y j)^2)]
  simp only [← Finset.sum_mul, rowCap, colCap, norm2, Finset.mul_sum, le_refl]

/-- A single-pair variation per coordinate with arbitrary mirrored wrappings. -/
theorem geometry (r : Fin n → Fin 3) (p q : Fin n → Fin 4) {w : ℝ}
    (hw : 0 ≤ w) (hu : w ≤ 1) :
    Bounded (fun i j => -((1-w)*wrapped r p i j+w*wrapped r q i j)) ((n:ℝ)+1) := by
  apply uniform
  intro i j
  rw [abs_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hu),abs_of_nonneg hw]
  linarith only [mul_le_mul_of_nonneg_left (component r p i j) (sub_nonneg.mpr hu),
      mul_le_mul_of_nonneg_left (component r q i j) hw]

theorem localScale {G f : ℝ} (hg : 0 ≤ G) (hf : 0 ≤ f) :
    (2*Real.pi)^2*G*f ≤ (44/7)^2*G*f := by
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hg) hf
  exact pow_le_pow_left₀ (by positivity) (by linarith [Real.pi_lt_d4]) 2

def Smooth (f : ℝ → ℝ) (W : ℝ) : Prop :=
    ∃ d a : ℝ → ℝ, (∀ t, HasDerivAt f (d t) t) ∧
      (∀ t, HasDerivAt d (a t) t) ∧ ∀ t, |a t| ≤ W

def Read (f : ℝ → ℝ) (A C i j u w p q : ℝ) : Prop :=
    ∃ l m r : ℝ, (i ≤ l ∧ l ≤ j) ∧ (u ≤ m ∧ m ≤ w) ∧ (p ≤ r ∧ r ≤ q) ∧
      A ≤ f m - f l ∧ C ≤ f m - f r

theorem reverse {f : ℝ → ℝ} {W : ℝ} (s : Smooth f W) :
    Smooth (fun t => -f t) W := by
  obtain ⟨d,a,p,q,h⟩ := s
  refine ⟨fun t => -d t, fun t => -a t, fun t => (p t).neg, fun t => (q t).neg, ?_⟩
  intro t
  simpa using h t

theorem certified {f : ℝ → ℝ} {B A C i j u w p q W : ℝ}
    (s : Smooth f W) (r : Read f A C i j u w p q) (ok : Box B A C i j u w p q) :
    B ≤ W := by
  obtain ⟨l,m,r,hl,hm,hr,hA,hC⟩ := r
  obtain ⟨d,a,p,q,h⟩ := s
  exact measured ok p q (fun t => (abs_le.mp (h t)).1) hl hm hr hA hC

theorem harmonicFamily {x v : ℝ → ι → ℝ} {s : ι → ℝ} {a b L W : ℝ} {H : ι → ι → ℝ}
    (y d : ℝ) (hx : ∀ t i, HasDerivAt (fun z => x z i) (v t i) t)
    (hv : ∀ t i, HasDerivAt (fun z => v z i) (-s i*x t i) t)
    (ha : 0 < a) (hb : 0 < b) (hL : 0 ≤ L)
    (bounds : ∀ i, a^2 ≤ s i ∧ s i ≤ b^2) (norm : Bounded H L)
    (budget : ∀ t, norm2 (v t) + stored s (x t) ≤ W) :
    Smooth (reading H x y d) (factor a b * L * W) := by
  refine ⟨velocity H x v d, fun t => acceleration H s (x t) (v t),
    fun t => readingRate H y d t (hx t), fun t => oscillator H d t (hx t) (hv t), ?_⟩
  intro t
  exact (energy (x t) (v t) ha hb hL bounds norm).trans
    (mul_le_mul_of_nonneg_left (budget t)
      (mul_nonneg (le_trans zero_le_one (one_le_factor ha hb)) hL))

theorem ratio_mono {a b r : ℝ} (ha : 0 < a) (hb : a ≤ b) (hr : b ≤ r*a) :
    factor a b ≤ factor 1 r := by
  have H : 0 < b := ha.trans_le hb
  have P : 0 < r := pos_of_mul_pos_left (H.trans_le hr) ha.le
  unfold factor
  field_simp
  have h : a ≤ b*r := by
    have w : 1 ≤ r := le_of_mul_le_mul_right (by simpa using hb.trans hr) ha
    exact hb.trans (le_mul_of_one_le_right H.le w)
  linarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr h)]

def Window (f : ℝ → ℝ) (A C i j u w p q : ℝ) : Prop :=
    ∃ start : ℝ, Read (fun t => f (start+t)) A C i j u w p q

theorem across {f : ℝ → ℝ} {B A C i j u w p q W : ℝ}
    (s : Smooth f W) (r : Window f A C i j u w p q) (ok : Box B A C i j u w p q) :
    B ≤ W := by
  obtain ⟨start,e⟩ := r
  obtain ⟨d,a,x,y,h⟩ := s
  refine certified ⟨fun t => d (start+t), fun t => a (start+t), ?_, ?_, fun t => h _⟩ e ok
  · intro t
    simpa only [Function.comp_def, mul_one] using
      (x (start+t)).comp t ((hasDerivAt_id' t).const_add start)
  · intro t
    simpa only [Function.comp_def, mul_one] using
      (y (start+t)).comp t ((hasDerivAt_id' t).const_add start)

theorem monotone {f : ℝ → ℝ} {v w : ℝ} (s : Smooth f v) (h : v ≤ w) :
    Smooth f w := by
  obtain ⟨d,a,x,y,k⟩ := s
  exact ⟨d,a,x,y,fun t => (k t).trans h⟩

theorem noSignal {f : ℝ → ℝ} {a b r L W U B : ℝ}
    (ha : 0 < a) (hb : a ≤ b) (hr : b ≤ r*a) (hL : 0 ≤ L) (hw : 0 ≤ W) (hu : W ≤ U)
    (s : Smooth f (factor a b * L * W)) (data : ∀ v, Smooth f v → B ≤ v)
    (small : factor 1 r * L * U < B) : False := by
  have h := ratio_mono ha hb hr
  have j := (zero_le_one.trans (one_le_factor ha (ha.trans_le hb))).trans h
  exact small.not_ge ((data _ s).trans (mul_le_mul (mul_le_mul_of_nonneg_right h hL) hu hw
    (mul_nonneg j hL)))

/-- Direct energy scale in SI, in days and clock units of 10⁻¹⁸.
    The numerical constants are conventional inputs, including a fixed value of G. -/
theorem densitySI {f : ℝ} (hf : 0 ≤ f) :
    8*Real.pi*(6.67430/10^11)*(0.4*10^15*(1.602176634/10^19))
      * 86400^2 * 10^18 / 299792458^2 * f ≤
    8*3.14159265358979323847*(6.67430/10^11)*(0.4*10^15*(1.602176634/10^19))
      * 86400^2 * 10^18 / 299792458^2 * f := by
  refine mul_le_mul_of_nonneg_right ?_ hf
  linarith only [Real.pi_lt_d20]

def diag [DecidableEq ι] (e : ι → ℝ) (i j : ι) : ℝ := if i = j then e i else 0

theorem evaluateDiag [DecidableEq ι] (e x y : ι → ℝ) :
    pairing (diag e) x y = ∑ i, e i * (x i * y i) := by
  simp [pairing, diag, ite_mul]

theorem diagonalEnergy [DecidableEq ι] {e s : ι → ℝ} {L : ℝ} (x v : ι → ℝ)
    (hs : ∀ i, 0 ≤ s i) (hL : 0 ≤ L) (he : ∀ i, |e i| ≤ L) :
    |acceleration (diag e) s x v| ≤ L * (norm2 v + stored s x) := by
  have step := diagonal (x := x) (v := v) (force := restoring s x)
    (potential := fun i => s i * (x i)^2 / 2) hL he
  have hp : ∀ i, |x i * restoring s x i| ≤ 2 * (s i * (x i)^2 / 2) := by
    intro i
    rw [show x i * restoring s x i = s i * (x i)^2 by unfold restoring; ring,
        abs_of_nonneg (mul_nonneg (hs i) (sq_nonneg _))]
    exact le_of_eq (by ring)
  have a : acceleration (diag e) s x v =
      ∑ i, e i * ((v i)^2 - x i * restoring s x i) := by
    rw [acceleration, evaluateDiag, evaluateDiag, evaluateDiag, ← Finset.sum_add_distrib,
        div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [a]
  simpa only [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num), Finset.sum_add_distrib,
    norm2, stored] using step hp

theorem independentFamily [DecidableEq ι] {x v : ℝ → ι → ℝ} {s e : ι → ℝ} {L W : ℝ}
    (y d : ℝ) (hx : ∀ t i, HasDerivAt (fun z => x z i) (v t i) t)
    (hv : ∀ t i, HasDerivAt (fun z => v z i) (-s i*x t i) t)
    (hs : ∀ i, 0 ≤ s i) (hL : 0 ≤ L) (he : ∀ i, |e i| ≤ L)
    (budget : ∀ t, norm2 (v t) + stored s (x t) ≤ W) :
    Smooth (reading (diag e) x y d) (L * W) := by
  refine ⟨velocity (diag e) x v d, fun t => acceleration (diag e) s (x t) (v t),
    fun t => readingRate (diag e) y d t (hx t),
    fun t => oscillator (diag e) d t (hx t) (hv t), ?_⟩
  intro t
  exact (diagonalEnergy (x t) (v t) hs hL he).trans
    (mul_le_mul_of_nonneg_left (budget t) hL)

end BudgetLaw
