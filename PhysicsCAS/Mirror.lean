module

public import PhysicsCAS.Origin

/-! Paired radii. Conditional tests in the leading quadratic response
    to a coherent, spatially homogeneous light field. -/
@[expose] public section
noncomputable section
namespace MirrorLaw

/-- Each of three pairs has curvature parameter -1, 0, or 1. Fewer pairs
    are padded with zero-curvature, unoccupied slots. -/
def track (i : Fin 3) : ℤ := (i.val : ℤ) - 1

/-- Empty subset, plus circle, minus circle, both circles. -/
def slope (j : Fin 4) : ℤ := if j.val = 1 then 1 else if j.val = 2 then -1 else 0

def count (j : Fin 4) : ℤ := if j.val = 3 then 2 else if j.val = 0 then 0 else 1

def halfVolume (a b c : Fin 3) : ℤ := -(track a + track b + track c)

def exponent (a b c : Fin 3) (i j k : Fin 4) : ℤ :=
  (slope i + slope j + slope k)^2 - track a * count i - track b * count j - track c * count k

def limits (v p : ℤ) : Prop :=
  (-3 ≤ v ∧ v ≤ 3) ∧ (-12 ≤ p ∧ p ≤ 12) ∧ (-(9+v) ≤ p ∧ p ≤ 9+v) ∧
  ((p = 1 ∨ p = -1) → -2 ≤ v ∧ v ≤ 2) ∧ (p = -1 → v ≤ 0)

instance (v p : ℤ) : Decidable (limits v p) := by unfold limits; infer_instance

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
/-- A single finite lemma applies to all three gauge sectors independently. -/
theorem enumerate : ∀ (a b c : Fin 3) (i j k : Fin 4),
    limits (halfVolume a b c) (exponent a b c i j k) := by
  decide +kernel

/-- Minimum colour size, lower bound on the signed volume and maximum
    magnitude of the electroweak exponent. -/
def Case (d v h : ℤ) : Prop :=
  (d = 5 ∧ -2 ≤ v ∧ v ≤ 2 ∧ h = 9+v) ∨ (d = 10 ∧ v = -3 ∧ h = 12)

def turn (c v : ℤ) : ℤ := if 0 ≤ c then v else -v

def minimum (c : ℤ) : ℤ := if turn c c = 1 then 5 else 10

def base (c v : ℤ) : ℤ := if turn c c = 1 then turn c v else -3

def ceiling (c v : ℤ) : ℤ := if turn c c = 1 then 9+turn c v else 12

theorem classify {c v y l : ℤ} (hc : c ≠ 0) (pc : limits v c) (py : limits v y)
    (pl : limits v l) :
    let d := minimum c
    let b := base c v
    let h := ceiling c v
    Case d b h ∧ d ≤ 5*turn c c ∧ 0 < turn c c ∧ b ≤ turn c v ∧
      (-h ≤ turn c y ∧ turn c y ≤ h) ∧ (-h ≤ turn c l ∧ turn c l ≤ h) := by
  unfold limits at pc py pl
  dsimp [minimum, base, ceiling, turn, Case]
  split_ifs <;> omega

def mix (x p q : ℝ) := (1-x)*p+x*q

def Supports (r h p q : ℝ) := 0 ≤ p ∧ 0 ≤ q ∧ 3*h*r ≤ 2*p*q

theorem blend {x r h p q P Q : ℝ}
    (hx : 0 ≤ x) (hx' : x ≤ 1)
    (ha : Supports r h p q) (hb : Supports r h P Q) (hop : (P-p)*(Q-q) ≤ 0) :
    Supports r h (mix x p P) (mix x q Q) := by
  obtain ⟨hp,hq,ha⟩ := ha
  obtain ⟨hP,hQ,hb⟩ := hb
  have hz := sub_nonneg.mpr hx'
  unfold Supports mix
  refine ⟨add_nonneg (mul_nonneg hz hp) (mul_nonneg hx hP),
          add_nonneg (mul_nonneg hz hq) (mul_nonneg hx hQ), ?_⟩
  have h := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hx hz) hop
  linarith only [h, mul_le_mul_of_nonneg_left ha hz, mul_le_mul_of_nonneg_left hb hx]

/-- S is the QCD coefficient of the source. A is its electromagnetic
    coefficient. q is the QCD contrast and -a the electromagnetic contrast. -/
def Edge (r h d v S A q a : ℝ) : Prop :=
  Supports r h (d*S+v-h*A) (d*q+h*a) ∧ Supports r h (d*S+v+h*A) (d*q-h*a)

theorem wholeEdge {r h d v S A q a u : ℝ} (hh : 0 < h) (hu : |u| ≤ h)
    (hA : 0 ≤ A) (ha : 0 ≤ a) (scores : Edge r h d v S A q a) :
    Supports r h (d*S+v+u*A) (d*q-u*a) := by
  obtain ⟨lo,hi⟩ := abs_le.mp hu
  let x := (h+u)/(2*h)
  have hx : 0 ≤ x := div_nonneg (by linarith) (by linarith)
  have hx' : x ≤ 1 := by
    apply (div_le_iff₀ (show 0 < 2*h by positivity)).mpr
    linarith
  have hd : (d*S+v+h*A)-(d*S+v-h*A) ≥ 0 := by linarith [mul_nonneg hh.le hA]
  have he : (d*q-h*a)-(d*q+h*a) ≤ 0 := by linarith [mul_nonneg hh.le ha]
  have hs := blend hx hx' scores.1 scores.2 (mul_nonpos_of_nonneg_of_nonpos hd he)
  have eq₁ : mix x (d*S+v-h*A) (d*S+v+h*A) = d*S+v+u*A := by
    dsimp [mix,x]
    field_simp
    ring
  have eq₂ : mix x (d*q+h*a) (d*q-h*a) = d*q-u*a := by
    dsimp [mix,x]
    field_simp
    ring
  rwa [eq₁,eq₂] at hs

theorem chargeInterval {r h d v s S A q Q a u x : ℝ} (hh : 0 < h) (hu : |u| ≤ h)
    (hA : 0 ≤ A) (ha : 0 ≤ a) (hd : 0 ≤ d) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hs : s ≤ S) (hq : Q ≤ q)
    (lo : Edge r h d v s A q a) (hi : Edge r h d v S A Q a) :
    Supports r h (d*(mix x s S)+v+u*A) (d*(mix x q Q)-u*a) := by
  have left := wholeEdge hh hu hA ha lo
  have right := wholeEdge hh hu hA ha hi
  have hp : d*s+v+u*A ≤ d*S+v+u*A := by linarith [mul_le_mul_of_nonneg_left hs hd]
  have hq' : d*Q-u*a ≤ d*q-u*a := by linarith [mul_le_mul_of_nonneg_left hq hd]
  have h := blend hx hx' left right
    (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hp) (sub_nonpos.mpr hq'))
  rw [show d*mix x s S+v+u*A = mix x (d*s+v+u*A) (d*S+v+u*A) by unfold mix; ring,
      show d*mix x q Q-u*a = mix x (d*q-u*a) (d*Q-u*a) by unfold mix; ring]
  exact h

def Table (r s S A q Q a : ℝ) : Prop :=
  ∀ d v h : ℤ, Case d v h →
    Edge r h d v s A q a ∧ Edge r h d v S A Q a

theorem orient {r w j u : ℝ} (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hj : -r ≤ j ∧ j ≤ r) (hu : -r ≤ u ∧ u ≤ r) :
    |mix w j u| ≤ r := by
  unfold mix
  have h0 := sub_nonneg.mpr hw'
  rw [abs_le]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hj.1 h0, mul_le_mul_of_nonneg_left hu.1 hw]
  · linarith only [mul_le_mul_of_nonneg_left hj.2 h0, mul_le_mul_of_nonneg_left hu.2 hw]

theorem larger {r h d D b v S A q a u : ℝ} (hd : d ≤ D) (hv : b ≤ v) (hs : 0 ≤ S)
    (hq : 0 ≤ q) (hb : Supports r h (d*S+b+u*A) (d*q-u*a)) :
    Supports r h (D*S+v+u*A) (D*q-u*a) := by
  obtain ⟨h₁,h₂,h₃⟩ := hb
  have f : d*S+b+u*A ≤ D*S+v+u*A := by linarith [mul_le_mul_of_nonneg_right hd hs]
  have g : d*q-u*a ≤ D*q-u*a := by linarith [mul_le_mul_of_nonneg_right hd hq]
  refine ⟨h₁.trans f,h₂.trans g,h₃.trans ?_⟩
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul f g h₂ (h₁.trans f)) (by norm_num)

/-- The average and the second harmonic of a quadratic coupling have the
    same coefficient. The frequency ratio carries only the harmonic here. -/
theorem harmonic (b d e z t : ℝ) :
    b*d*(z*t)^2 = 2*b*d*(z^2/4)*(1+(2*t^2-1)) ∧
    e*(z*t)^2/2 = e*(z^2/4)*(1+(2*t^2-1)) := by
  constructor <;> ring

theorem fromSupport {r h f g n z u : ℝ} (hr : 0 ≤ r) (hn : 0 < n) (hn' : n ≤ 3)
    (hz : 0 ≤ z) (hu : |u| ≤ h) (hb : Supports r h f g) :
    r * (|u|/n*z) ≤ 2*(f/n)*(g/n)*z := by
  have hl := mul_le_mul_of_nonneg_right (mul_le_mul hn' hu (abs_nonneg _) (by norm_num)) hr
  have hh : r*(|u|/n) ≤ 2*(f/n)*(g/n) := by
    field_simp
    linarith only [hl, hb.2.2]
  rw [← mul_assoc r]
  exact mul_le_mul_of_nonneg_right hh hz

/-- K is the colour response, w the weak weight, x the fractional position
    inside the nuclear interval. z is the squared field amplitude divided by
    four. The orientation fixes the colour sign without changing the product
    of the two mass curvatures or the absolute clock amplitude. -/
theorem uniform {r s S A q Q a : ℝ} (hr : 0 ≤ r)
    (hs : 0 ≤ s) (hs' : s ≤ S) (hA : 0 ≤ A) (hq : 0 ≤ Q) (hq' : Q ≤ q) (ha : 0 ≤ a)
    (checks : Table r s S A q Q a)
    {c v y l : ℤ} (hc : c ≠ 0) (pc : limits v c) (py : limits v y) (pl : limits v l)
    {K w x n z : ℝ} (hK : 5 ≤ K) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hn : 0 < n) (hn' : n ≤ 3) (hz : 0 ≤ z) :
    let D := K * turn c c
    let u := mix w (turn c y) (turn c l)
    let source := D*mix x s S + turn c v + u*A
    let contrast := D*mix x q Q - u*a
    r * (|u|/n*z) ≤ 2*(source/n)*(contrast/n)*z := by
  obtain ⟨reg,hd,hc',hv,hy,hl⟩ := classify hc pc py pl
  obtain ⟨lo,hi⟩ := checks _ _ _ reg
  have a₁ : 0 < (minimum c : ℝ) := by
    exact_mod_cast (show 0 < minimum c by unfold Case at reg; omega)
  have a₂ : 0 < (ceiling c v : ℝ) := by
    exact_mod_cast (show 0 < ceiling c v by unfold Case at reg; omega)
  have hu := orient (r := (ceiling c v : ℝ)) (j := (turn c y : ℝ)) (u := (turn c l : ℝ))
    hw hw' (by exact_mod_cast hy) (by exact_mod_cast hl)
  have hd' : (minimum c : ℝ) ≤ K * turn c c := by
    have := mul_le_mul_of_nonneg_right hK (show 0 ≤ (turn c c : ℝ) by exact_mod_cast hc'.le)
    exact le_trans (by exact_mod_cast hd) this
  have low := chargeInterval a₂ hu hA ha a₁.le hx hx' hs' hq' lo hi
  have hS' : 0 ≤ mix x s S :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hx') hs) (mul_nonneg hx (hs.trans hs'))
  have hQ' : 0 ≤ mix x q Q :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hx') (hq.trans hq')) (mul_nonneg hx hq)
  exact fromSupport hr hn hn' hz hu
    (larger hd' (show (base c v : ℝ) ≤ turn c v by exact_mod_cast hv) hS' hQ' low)

/-- Universal test in the physical (unoriented) variables. The three
    subsets are chosen separately on the same three pairs of circles. -/
theorem every {r s S A q Q a : ℝ} (hr : 0 ≤ r)
    (hs : 0 ≤ s) (hs' : s ≤ S) (hA : 0 ≤ A) (hq : 0 ≤ Q) (hq' : Q ≤ q) (ha : 0 ≤ a)
    (checks : Table r s S A q Q a)
    (i j k : Fin 3) (c₁ c₂ c₃ y₁ y₂ y₃ l₁ l₂ l₃ : Fin 4)
    (hc : exponent i j k c₁ c₂ c₃ ≠ 0)
    {K w x n z : ℝ} (hK : 5 ≤ K) (hw : 0 ≤ w) (hw' : w ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1) (hn : 0 < n) (hn' : n ≤ 3) (hz : 0 ≤ z) :
    let D := K * exponent i j k c₁ c₂ c₃
    let u := mix w (exponent i j k y₁ y₂ y₃) (exponent i j k l₁ l₂ l₃)
    let source := -(D*mix x s S + halfVolume i j k + u*A) / n
    let contrast := -(D*mix x q Q - u*a) / n
    r * (|u|/n*z) ≤ 2*source*contrast*z := by
  have h := uniform hr hs hs' hA hq hq' ha checks hc
    (enumerate i j k c₁ c₂ c₃) (enumerate i j k y₁ y₂ y₃)
    (enumerate i j k l₁ l₂ l₃) hK hw hw' hx hx' hn hn' hz
  have neg : ∀ a b : ℝ, mix w (-a) (-b) = -mix w a b := by intros; unfold mix; ring
  by_cases hp : 0 ≤ exponent i j k c₁ c₂ c₃
  · simpa only [turn, hp, ↓reduceIte, neg_div, mul_neg, neg_mul, neg_neg] using h
  · have sub : ∀ a b : ℝ, -a - -b = -(a-b) := by intros; ring
    simp only [turn, hp, ↓reduceIte, Int.cast_neg, neg, abs_neg, mul_neg, neg_mul,
      ← neg_add, sub] at h
    dsimp
    simpa only [neg_div, mul_neg, neg_mul, neg_neg] using h

/-- A second source distinguishes vanishing charge from vanishing response.
    Here D is the signed colour curvature and e the optical curvature.
    The first and second contrasts are oriented Sun minus Earth and Ti minus V. -/
theorem signs {D e Q A q a z : ℝ}
    (hD : 5/6 ≤ |D|) (he : |e| ≤ 7) (hQ : 0.03685 ≤ Q) (hA : |A| ≤ 0.001337)
    (hq : 0.0001717 ≤ q) (ha : |a| ≤ 0.00000956) (hz : 0 ≤ z) :
    (4.64/10^7) * (|e| * z) ≤ 2*(D*Q+e*A)*(D*q+e*a)*z := by
  have pos : ∀ d : ℝ, 5/6 ≤ d → ∀ u : ℝ, |u| ≤ 7 →
      (4.64/10^7) * (|u| * z) ≤ 2*(d*Q+u*A)*(d*q+u*a)*z := by
    intro d hd u hu
    have h₁ : |u*A| ≤ 7*0.001337 := by
      rw [abs_mul]
      exact mul_le_mul hu hA (abs_nonneg _) (by norm_num)
    have h₂ : |u*a| ≤ 7*0.00000956 := by
      rw [abs_mul]
      exact mul_le_mul hu ha (abs_nonneg _) (by norm_num)
    have f : 0.02134 ≤ d*Q + u*A := by
      linarith only [(abs_le.mp h₁).1,
        mul_le_mul hd hQ (by norm_num) (show 0 ≤ d by linarith)]
    have g : 0.00007616 ≤ d*q + u*a := by
      linarith only [(abs_le.mp h₂).1,
        mul_le_mul hd hq (by norm_num) (show 0 ≤ d by linarith)]
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hz
    linarith only [hu, mul_le_mul f g (by norm_num) (show 0 ≤ d*Q+u*A by linarith)]
  rcases le_total 0 D with h|h
  · rw [abs_of_nonneg h] at hD
    exact pos D hD e he
  · rw [abs_of_nonpos h] at hD
    have bound := pos (-D) hD (-e) (by rwa [abs_neg])
    simpa only [abs_neg, neg_mul, ← neg_add, mul_neg, neg_neg] using bound

theorem sourceGap {D e Q A : ℝ}
    (hD : 5/6 ≤ |D|) (he : |e| ≤ 7) (hQ : 0.03685 ≤ Q) (hA : |A| ≤ 0.001337) :
    0.02134 ≤ |D*Q+e*A| := by
  have h := abs_sub (D*Q+e*A) (e*A)
  rw [add_sub_cancel_right, abs_mul D, abs_mul e] at h
  have h₁ := mul_le_mul hD (hQ.trans (le_abs_self _)) (by norm_num) (abs_nonneg _)
  have h₂ := mul_le_mul he hA (abs_nonneg _) (by norm_num)
  linarith

/-- Eliminate the colour curvature by two material contrasts. -/
theorem pairGate {D e z s p q a b r M : ℝ} (hz : 0 ≤ z)
    (hp : 0 < |p|+|q|) (hr : (|p|+|q|)*r ≤ |a*q-b*p|)
    (h₁ : |2*s*(D*p+e*a)*z| ≤ M) (h₂ : |2*s*(D*q+e*b)*z| ≤ M) :
    2 * |s| * (|e| * z)*r ≤ M := by
  have ht : |2*s*e*z*(a*q-b*p)| ≤ (|p|+|q|)*M := by
    rw [show 2*s*e*z*(a*q-b*p) = q*(2*s*(D*p+e*a)*z)-p*(2*s*(D*q+e*b)*z) by ring]
    refine le_trans (abs_sub _ _) ?_
    rw [abs_mul q, abs_mul p]
    linarith only [mul_le_mul_of_nonneg_left h₁ (abs_nonneg q),
                    mul_le_mul_of_nonneg_left h₂ (abs_nonneg p)]
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hz, abs_of_pos (by norm_num : (0:ℝ)<2)] at ht
  apply le_of_mul_le_mul_left _ hp
  linarith only [ht, mul_le_mul_of_nonneg_left hr (show 0 ≤ 2 * |s| * |e| * z by positivity)]

theorem twoSources {z e s t g r M : ℝ}
    (hz : 0 ≤ z) (hr : 0 ≤ r) (gap : g ≤ |s-t|)
    (hs : 2 * |s| * (|e| * z)*r ≤ M) (ht : 2 * |t| * (|e| * z)*r ≤ M) :
    g*r*(|e| * z) ≤ M := by
  have h := gap.trans (abs_sub s t)
  linarith only [hs, ht,
    mul_le_mul_of_nonneg_right h (show 0 ≤ r*(|e| * z) by positivity)]

end MirrorLaw
