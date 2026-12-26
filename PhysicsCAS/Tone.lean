module

public import PhysicsCAS.Mirror

/-! A circle of unknown phases. All observations are affine contrasts with
    bounds that can depend on the amplitude of the harmonic. -/
@[expose] public section
noncomputable section
namespace ToneLaw

def px (t : ℝ) : ℝ := (1-t^2)/(1+t^2)
def py (t : ℝ) : ℝ := (2*t)/(1+t^2)

theorem quarter {x y : ℝ} (hc : x^2+y^2=1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = px t ∧ y = py t := by
  have hp : 0 < 1+x := by positivity
  let t := y/(1+x)
  have hu : y ≤ 1 := by nlinarith [sq_nonneg x]
  have den : 0 < 1+t^2 := by positivity
  refine ⟨t, div_nonneg hy hp.le, (div_le_iff₀ hp).mpr (by linarith), ?_, ?_⟩
  · unfold px
    rw [eq_div_iff den.ne']
    dsimp [t]
    field_simp
    linear_combination (x+1)*hc
  · unfold py
    rw [eq_div_iff den.ne']
    dsimp [t]
    field_simp
    linear_combination y*hc

theorem circle {x y : ℝ} (hc : x^2+y^2=1) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
       ((x = px t ∧ y = py t) ∨ (x = -py t ∧ y = px t) ∨
        (x = -px t ∧ y = -py t) ∨ (x = py t ∧ y = -px t)) := by
  rcases le_total 0 x with hx|hx <;> rcases le_total 0 y with hy|hy
  · obtain ⟨t,l,h,a,b⟩ := quarter hc hx hy
    exact ⟨t,l,h,.inl ⟨a,b⟩⟩
  · obtain ⟨t,l,h,a,b⟩ := quarter (x := -y) (y := x) (by nlinarith) (by linarith) hx
    exact ⟨t,l,h,.inr (.inr (.inr ⟨b,by linarith⟩))⟩
  · obtain ⟨t,l,h,a,b⟩ := quarter (x := y) (y := -x) (by nlinarith) hy (by linarith)
    exact ⟨t,l,h,.inr (.inl ⟨by linarith,a⟩)⟩
  · obtain ⟨t,l,h,a,b⟩ := quarter (x := -x) (y := -y) (by nlinarith) (by linarith) (by linarith)
    exact ⟨t,l,h,.inr (.inr (.inl ⟨by linarith,by linarith⟩))⟩

def poly (c s v u w : ℝ) : ℝ := c*(1-u*w) + s*(u+w) - v*(1+u*w)

def Tests (c s v l r : ℝ) : Prop :=
  0 ≤ poly c s v l l ∧ 0 ≤ poly c s v l r ∧ 0 ≤ poly c s v r r

theorem bernstein {t c s v l r : ℝ} (hl : l ≤ t) (hr : t ≤ r)
    (h : Tests c s v l r) : 0 ≤ poly c s v t t := by
  obtain ⟨h₁,h₂,h₃⟩ := h
  rcases (hl.trans hr).eq_or_lt with h|h
  · rwa [le_antisymm hl (by linarith)] at h₁
  have id : (r-l)^2 * poly c s v t t =
       (r-t)^2 * poly c s v l l +
       2*(r-t)*(t-l) * poly c s v l r +
       (t-l)^2 * poly c s v r r := by unfold poly; ring
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos (sub_pos.mpr h))
  rw [id]
  have := sub_nonneg.mpr hl
  have := sub_nonneg.mpr hr
  exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) h₁)
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hr)) (sub_nonneg.mpr hl)) h₂))
    (mul_nonneg (sq_nonneg _) h₃)

def Seen (A c s h e x y : ℝ) : Prop := A*(c*x+s*y) ≤ h+e*A

theorem arc {A c s h e t l r cap : ℝ} (hA : 0 ≤ A)
    (hc : 0 < cap) (hh : 0 < h) (hl : l ≤ t) (hr : t ≤ r)
    (seen : Seen A c s h e (px t) (py t)) (hs : Tests c s (e+h/cap) l r) :
    A ≤ cap := by
  have v := bernstein hl hr hs
  have f : e+h/cap ≤ c*px t + s*py t := by
    unfold px py
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div,
        le_div_iff₀ (show 0 < 1+t^2 by positivity)]
    unfold poly at v
    linarith only [v]
  unfold Seen at seen
  have p : A*(h/cap) ≤ h := by linarith only [seen, mul_le_mul_of_nonneg_left f hA]
  rw [← mul_div_assoc, div_le_iff₀ hc, mul_comm h] at p
  exact le_of_mul_le_mul_right p hh

theorem rot1 {A c s h e x y : ℝ} (q : Seen A c s h e (-y) x) :
    Seen A s (-c) h e x y := by unfold Seen at *; linarith

theorem rot2 {A c s h e x y : ℝ} (q : Seen A c s h e (-x) (-y)) :
    Seen A (-c) (-s) h e x y := by unfold Seen at *; linarith

theorem rot3 {A c s h e x y : ℝ} (q : Seen A c s h e y (-x)) :
    Seen A (-s) c h e x y := by unfold Seen at *; linarith

/-- A two-reading contrast eliminates the constant bias. -/
theorem eliminate {A c s h e a b H E x y m u v U V t w : ℝ}
    (hi : m + w*t + A*(c*x+s*y) ≤ u+h+e*A)
    (lo : v-H-E*A ≤ m + w*U + A*(a*x+b*y))
    (slope : V = t-U) :
    w*V + A*((c-a)*x+(s-b)*y) ≤ u-v+h+H+(e+E)*A := by
  rw [slope]
  linarith

/-- A positive combination whose first time moment vanishes eliminates
    the linear drift as well. -/
theorem combine {A c s h e a b H E x y u v w l r : ℝ}
    (hi : w*u + A*(c*x+s*y) ≤ h+e*A)
    (lo : w*v + A*(a*x+b*y) ≤ H+E*A) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (hz : l*u+r*v = 0) :
    Seen A (l*c+r*a) (l*s+r*b) (l*h+r*H) (l*e+r*E) x y := by
  unfold Seen
  linarith only [mul_le_mul_of_nonneg_left hi hl, mul_le_mul_of_nonneg_left lo hr,
     congrArg (fun m => w*m) hz]

/-- Given a nominal phase and an error interval, the smaller window is
    sufficient for every perturbation, the larger one is necessary. -/
theorem windows {A b c y e d z : ℝ} (hA : 0 ≤ A) (he : |z| ≤ e) :
    (|b+A*c-y| ≤ d-e*A → |b+A*(c+z)-y| ≤ d) ∧
    (|b+A*(c+z)-y| ≤ d → |b+A*c-y| ≤ d+e*A) := by
  have h := abs_le.mp he
  have a := mul_le_mul_of_nonneg_left h.1 hA
  have g := mul_le_mul_of_nonneg_left h.2 hA
  simp only [abs_le]
  constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

theorem projection {gain period fraction weak r cap : ℝ}
    (hg : 0 ≤ gain) (hf : 0 ≤ fraction) (hw : weak ≤ |r|)
    (hm : cap < weak * gain * period^2 * fraction)
    (test : |r| * gain * period^2 * fraction ≤ cap) : False := by
  exact (not_lt_of_ge test) (hm.trans_le (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw hg) (sq_nonneg _)) hf))

end ToneLaw
