module

public import PhysicsCAS.Casimir
public import Mathlib.Tactic.LinearCombination

/-! Eliminate two arbitrary volume coefficients in a family of Fourier amplitudes. -/
@[expose] public section
noncomputable section
namespace Tension

set_option maxHeartbeats 2000000

/-- Alternating interval update of a positive continued fraction. -/
theorem fraction {x a z l u : ℝ} (ha : 0 ≤ a) (hz : 0 < z)
    (hl : 0 ≤ l) (lo : l ≤ x) (hi : x ≤ u) :
    1/(1+(a/z)*u) ≤ 1/(1+(a/z)*x) ∧ 1/(1+(a/z)*x) ≤ 1/(1+(a/z)*l) := by
  have hx := hl.trans lo
  exact ⟨one_div_le_one_div_of_le (by positivity)
    (add_le_add_right (mul_le_mul_of_nonneg_left hi (by positivity)) _),
    one_div_le_one_div_of_le (by positivity)
    (add_le_add_right (mul_le_mul_of_nonneg_left lo (by positivity)) _)⟩

/-- If D_n = D_(n+1) + a D_(n+2), consecutive ratios obey the
    continued fraction recurrence. -/
theorem ratios {x y z a : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x = y+a*z) :
    y/x = 1/(1+a*(z/y)) := by
  rw [← mul_div_assoc, ← div_self (ne_of_gt hy), ← add_div, ← h]
  field_simp

/-- An unknown even part and an unknown signed odd part cancel within
    each parity, regardless of their sizes. -/
theorem difference {s a b c d x y u v p q : ℝ}
    (hx : x=p*a+q*b+u+s*v) (hy : y=p*c+q*d+u+s*v) :
    x-y=(a-c)*p+(b-d)*q := by rw [hx,hy]; ring

theorem scale {x t h z b : ℝ} {k p : ℕ} (ht : 0 < t) (hh : t ≤ h)
    (hp : p ≤ k) (hz : 0 ≤ z) (hb : 0 ≤ b) (hx : |x| *t^p ≤ b*z) :
    |x| *t^k ≤ b*h^(k-p)*z := by
  calc
    _ = (|x| *t^p)*t^(k-p) := by rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hp]
    _ ≤ (b*z)*h^(k-p) := mul_le_mul hx (pow_le_pow_left₀ ht.le hh _) (by positivity) (by positivity)
    _ = _ := by ring

theorem pair {x y s t z w : ℝ} (hw : 0 ≤ w) (hx : |x| *w ≤ s*z) (hy : |y| *w ≤ t*z) :
    |x-y| *w ≤ (s+t)*z := by
  linarith [mul_le_mul_of_nonneg_right (abs_sub x y) hw]

structure Interval where
  lo : ℚ
  hi : ℚ

def Interval.mem (a : Interval) (x : ℝ) := (a.lo:ℝ) ≤ x ∧ x ≤ a.hi

abbrev Interval.norm (a : Interval) : ℚ := max (-a.lo) a.hi
abbrev Interval.low (a b : Interval) : ℚ :=
  min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi))
abbrev Interval.high (a b : Interval) : ℚ :=
  max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))

theorem bounded {a : Interval} {x : ℝ} (hx : a.mem x) : |x| ≤ a.norm := by
  have p : -(a.lo:ℝ) ≤ a.norm := by exact_mod_cast (le_max_left (-a.lo) a.hi)
  have q : (a.hi:ℝ) ≤ a.norm := by exact_mod_cast (le_max_right (-a.lo) a.hi)
  exact abs_le.mpr ⟨by linarith [hx.1],hx.2.trans q⟩

theorem edge {x y l r : ℝ} (h : l ≤ x) (g : x ≤ r) :
    min (l*y) (r*y) ≤ x*y ∧ x*y ≤ max (l*y) (r*y) := by
  rcases le_total 0 y with p | p
  · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right h p),
      le_trans (mul_le_mul_of_nonneg_right g p) (le_max_right _ _)⟩
  exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right g p),
    le_trans (mul_le_mul_of_nonpos_right h p) (le_max_left _ _)⟩

theorem corners {a b : Interval} {x y : ℝ} (hx : a.mem x) (hy : b.mem y) :
    (a.low b:ℝ) ≤ x*y ∧ x*y ≤ a.high b := by
  have p := edge (y:=y) hx.1 hx.2
  have l := edge (y:=(a.lo:ℝ)) hy.1 hy.2
  have r := edge (y:=(a.hi:ℝ)) hy.1 hy.2
  rw [mul_comm y, mul_comm (b.lo:ℝ), mul_comm (b.hi:ℝ)] at l r
  unfold Interval.low Interval.high
  push_cast
  exact ⟨le_trans (min_le_min l.1 r.1) p.1,le_trans p.2 (max_le_max l.2 r.2)⟩

theorem row {x y a b K L R S Z : ℝ} (_hz : 0 ≤ Z)
    (ha : |a| ≤ K) (hb : |b| ≤ L) (hx : |x| ≤ R*Z) (hy : |y| ≤ S*Z) :
    |a*x-b*y| ≤ (K*R+L*S)*Z := by
  have p := abs_sub (a*x) (b*y)
  rw [abs_mul,abs_mul] at p
  exact le_trans p (by
    rw [add_mul,mul_assoc,mul_assoc]
    exact add_le_add (mul_le_mul ha hx (abs_nonneg _) (le_trans (abs_nonneg _) ha))
      (mul_le_mul hb hy (abs_nonneg _) (le_trans (abs_nonneg _) hb)))

abbrev Checked (a b c d : Interval) (s t k : ℚ) :=
  0 < k ∧ 0 ≤ s ∧ 0 ≤ t ∧
    let det := max (a.low d - b.high c) (b.low c - a.high d)
    k*(d.norm*s+b.norm*t) ≤ det ∧ k*(c.norm*s+a.norm*t) ≤ det

def Independent (a b c d : Interval) (s t k : ℚ) : Prop :=
  ∀ x y u v P Q Z : ℝ, a.mem x → b.mem y → c.mem u → d.mem v → 0 ≤ Z →
    |x*P+y*Q| ≤ s*Z → |u*P+v*Q| ≤ t*Z →
    (k:ℝ) * max |P| |Q| ≤ Z

abbrev Verified (a b c d : Interval) (s t k : ℚ) :=
  Checked a b c d s t k ∧
    0 < max (a.low d - b.high c) (b.low c - a.high d)

theorem independent {a b c d : Interval} {s t k : ℚ}
    (ok : Verified a b c d s t k) : Independent a b c d s t k := by
  intro x y u v P Q Z hx hy hu hv hz hp hq
  let f := max (a.low d - b.high c) (b.low c - a.high d)
  obtain ⟨⟨hk,_,_,h1,h2⟩,hf⟩ := ok
  have df : 0 < (f:ℝ) := by exact_mod_cast hf
  have dk : 0 < (k:ℝ) := by exact_mod_cast hk
  have e1 : (k:ℝ)*((d.norm:ℝ)*s+(b.norm:ℝ)*t) ≤ f := by exact_mod_cast h1
  have e2 : (k:ℝ)*((c.norm:ℝ)*s+(a.norm:ℝ)*t) ≤ f := by exact_mod_cast h2
  have det : (f:ℝ) ≤ |x*v-y*u| := by
    have j := corners hx hv
    have l := corners hy hu
    unfold Interval.low Interval.high at j l
    push_cast at j l
    dsimp [f]
    push_cast
    exact max_le (by linarith [le_abs_self (x*v-y*u)]) (by linarith [neg_le_abs (x*v-y*u)])
  have r1 := row hz (bounded hv) (bounded hy) hp hq
  have r2 := row hz (bounded hx) (bounded hu) hq hp
  rw [show v*(x*P+y*Q)-y*(u*P+v*Q)=(x*v-y*u)*P by ring,abs_mul] at r1
  rw [show x*(u*P+v*Q)-u*(x*P+y*Q)=(x*v-y*u)*Q by ring,abs_mul,add_comm] at r2
  have dpos := df.trans_le det
  rw [mul_max_of_nonneg _ _ dk.le]
  refine max_le (le_of_mul_le_mul_left ?_ dpos) (le_of_mul_le_mul_left ?_ dpos)
  · linarith [mul_le_mul_of_nonneg_left r1 dk.le,
      mul_le_mul_of_nonneg_right (e1.trans det) hz]
  · linarith [mul_le_mul_of_nonneg_left r2 dk.le,
      mul_le_mul_of_nonneg_right (e2.trans det) hz]

theorem same {a b p q k : ℝ} (hk : 0 ≤ k) (hab : 0 ≤ a*b)
    (hpq : 0 ≤ p*q) (ha : k ≤ |a|) (hb : k ≤ |b|) :
    k*max |p| |q| ≤ |a*p+b*q| := by
  have h : 0 ≤ a*p*(b*q) := by nlinarith [mul_nonneg hab hpq]
  have x : |a*p| ≤ |a*p+b*q| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs,sq_abs]
    nlinarith [sq_nonneg (b*q)]
  have y : |b*q| ≤ |a*p+b*q| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs,sq_abs]
    nlinarith [sq_nonneg (a*p)]
  rw [abs_mul] at x y
  rw [mul_max_of_nonneg _ _ hk]
  exact max_le ((mul_le_mul_of_nonneg_right ha (abs_nonneg _)).trans x)
    ((mul_le_mul_of_nonneg_right hb (abs_nonneg _)).trans y)

abbrev Directed (a b : Interval) (s k : ℚ) :=
  0 < s ∧ 0 < k ∧
  ((k*s ≤ a.lo ∧ k*s ≤ b.lo) ∨ (a.hi ≤ -(k*s) ∧ b.hi ≤ -(k*s)))

def Aligned (a b : Interval) (s k : ℚ) : Prop :=
  ∀ x y P Q Z : ℝ, a.mem x → b.mem y → 0 ≤ P*Q →
    |x*P+y*Q| ≤ s*Z → (k:ℝ) * max |P| |Q| ≤ Z

theorem aligned {a b : Interval} {s k : ℚ} (ok : Directed a b s k) : Aligned a b s k := by
  intro x y P Q Z hx hy hp h
  obtain ⟨hs,hk,u⟩ := ok
  have s' : 0 < (s:ℝ) := by exact_mod_cast hs
  have k' : 0 < (k:ℝ) := by exact_mod_cast hk
  have pos := mul_pos k' s'
  have j : 0 ≤ x*y ∧ k*(s:ℝ) ≤ |x| ∧ k*(s:ℝ) ≤ |y| := by
    rcases u with ⟨u,v⟩ | ⟨u,v⟩
    · have j : k*(s:ℝ) ≤ x := le_trans (by exact_mod_cast u) hx.1
      have m : k*(s:ℝ) ≤ y := le_trans (by exact_mod_cast v) hy.1
      exact ⟨mul_nonneg (pos.le.trans j) (pos.le.trans m),
        j.trans (le_abs_self _), m.trans (le_abs_self _)⟩
    have j : x ≤ -(k*(s:ℝ)) := hx.2.trans (by exact_mod_cast u)
    have m : y ≤ -(k*(s:ℝ)) := hy.2.trans (by exact_mod_cast v)
    exact ⟨mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith),
      by linarith [neg_le_abs x], by linarith [neg_le_abs y]⟩
  apply le_of_mul_le_mul_left _ s'
  linarith [same pos.le j.1 hp j.2.1 j.2.2]

/-- A seventh-order residual in the specified two-dimensional span,
    once its first component is removed, vanishes if its fourth does. -/
theorem seventh {a b : ℝ} (first : a=0) (fourth : 2*a/7-b/35=0) :
    b=0 ∧ a+2*b/5=0 := by constructor <;> linarith

theorem tune (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ u v : ℝ, u*v<0 ∧ a*u+b*v=0 := by
  exact ⟨b,-a,mul_neg_of_pos_of_neg hb (neg_neg_of_pos ha), by ring⟩

end Tension
