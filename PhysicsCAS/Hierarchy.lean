module

public import PhysicsCAS.Budget

/-! Conditional exclusions from several series. The additive zero of each instrument
may change, but the drift and the physical oscillatory term are common. -/

@[expose] public section
noncomputable section
namespace HierarchyLaw
open BudgetLaw

def Envelope (f : ℝ → ℝ) (d A : ℝ) : Prop :=
  ∃ a : ℝ, ∀ t, |f t - a - d*t| ≤ A

def Contrast (f : ℝ → ℝ) (gap jump first last : ℝ) : Prop :=
  ∃ s t : ℝ, (first ≤ s-t ∧ s-t ≤ last) ∧ gap ≤ f s - f t + jump

theorem pair {f : ℝ → ℝ} {d A h j l u : ℝ}
    (e : Envelope f d A) (m : Contrast f h j l u) :
    (0 ≤ d → h-j-u*d ≤ 2*A) ∧ (d ≤ 0 → h-j-l*d ≤ 2*A) := by
  obtain ⟨a,v⟩ := e
  obtain ⟨s,t,⟨hl,hu⟩,k⟩ := m
  have hs := (abs_le.mp (v s)).2
  have ht := (abs_le.mp (v t)).1
  constructor
  · intro h
    linarith only [k, hs, ht, mul_le_mul_of_nonneg_right hu h]
  · intro h
    linarith only [k, hs, ht, mul_le_mul_of_nonpos_right hl h]

theorem nonnegative {f : ℝ → ℝ} {d A : ℝ} (e : Envelope f d A) : 0 ≤ A := by
  obtain ⟨a,h⟩ := e
  exact (abs_nonneg _).trans (h 0)

variable {ι : Type} [Fintype ι]

theorem scale (x : ι → ℝ) (a : ℝ) :
    norm2 (fun i => a*x i) = a^2*norm2 x := by
  simp [norm2, mul_pow, Finset.mul_sum]

theorem cross {H : ι → ι → ℝ} {a c L : ℝ} (x y : ι → ℝ)
    (hn : Bounded H L) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    2*a*c*|pairing H x y| ≤ L * (a^2 * norm2 x + c^2 * norm2 y) := by
  have h := hn (fun i => a*x i) (fun i => c*y i)
  rw [scaleLeft, scaleRight, scale, scale, abs_mul, abs_mul, abs_of_nonneg ha,
      abs_of_nonneg hc] at h
  linarith only [h]

/-- Decomposition into two groups of modes. The diagonal blocks have relative
operator norm at most e. Squared frequencies are bounded below within each group. -/
def Split (H : ι → ι → ℝ) (x : ι → ℝ) (a c L W e : ℝ) : Prop :=
  ∃ y z, (∀ i, x i = y i + z i) ∧
    a^2*norm2 y + c^2*norm2 z ≤ W ∧
    |pairing H y y + pairing H z z| ≤ e*L*(norm2 y+norm2 z)

theorem expand {H : ι → ι → ℝ} {x y z : ι → ℝ} (h : ∀ i, x i = y i + z i) :
    pairing H x x = pairing H y y + pairing H z z + (pairing H y z + pairing H z y) := by
  simp only [pairing, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [h i,h j]
  ring

theorem amplitude {H : ι → ι → ℝ} {x : ι → ℝ} {a c L W e r g : ℝ}
    (ha : 0 < a) (hc : a ≤ c) (hl : 0 ≤ L) (he : 0 ≤ e)
    (hr : 1 ≤ r) (hg : 1 ≤ g) (hb : r*a ≤ g*c)
    (hn : Bounded H L) (hs : Split H x a c L W e) :
    2*a^2*r * |pairing H x x / 2| ≤ L*W*(g+e*r) := by
  obtain ⟨y,z,hx,hv,hd⟩ := hs
  have hcp := ha.trans_le hc
  have ycross := cross y z hn ha.le hcp.le
  have zcross := cross z y hn hcp.le ha.le
  have h1 : a*c*|pairing H y z + pairing H z y| ≤ L*W := by
    linarith only [ycross, zcross, mul_le_mul_of_nonneg_left hv hl,
      mul_le_mul_of_nonneg_left (abs_add_le (pairing H y z) (pairing H z y))
        (show 0 ≤ a*c by positivity)]
  have nz : 0 ≤ norm2 z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hy : a^2*(norm2 y+norm2 z) ≤ W := by
    linarith only [hv, mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le hc 2) nz]
  have h2 : a^2*|pairing H y y+pairing H z z| ≤ e*L*W := by
    linarith only [mul_le_mul_of_nonneg_left hy (show 0 ≤ e*L by positivity),
      mul_le_mul_of_nonneg_left hd (sq_nonneg a)]
  have kr : 0 ≤ r := zero_le_one.trans hr
  have kg : 0 ≤ g := zero_le_one.trans hg
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2), expand hx]
  linarith only [mul_le_mul_of_nonneg_left h1 kg, mul_le_mul_of_nonneg_left h2 kr,
    mul_le_mul_of_nonneg_right hb
      (show 0 ≤ a*|pairing H y z + pairing H z y| by positivity),
    mul_le_mul_of_nonneg_left
      (abs_add_le (pairing H y y + pairing H z z) (pairing H y z + pairing H z y))
      (show 0 ≤ a^2*r by positivity)]

theorem ratio {B E r k : ℝ} (hr : 1 ≤ r) (he : 0 < E)
    (hc : 2*r*B ≤ (1+r^2)*E) (hk : 1 ≤ k) (hm : k = 1 ∨ (1+k^2)*E ≤ 2*k*B) :
    k ≤ r := by
  rcases hm with q|q
  · exact q ▸ hr
  by_contra! z
  have h : 0 < k*r-1 := by
    nlinarith only [sub_pos.mpr z, hr, mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hr)]
  linarith only [mul_le_mul_of_nonneg_left hc (zero_le_one.trans hk),
    mul_le_mul_of_nonneg_left q (zero_le_one.trans hr),
    mul_pos (mul_pos (sub_pos.mpr z) h) he]

theorem necessary {A B a E r g e T k : ℝ}
    (_ha : 0 < a) (hr : 1 ≤ r) (hg : 1 ≤ g) (he : 0 < E)
    (hA : 0 ≤ A) (hT : 2*Real.pi ≤ a*T)
    (hc : 2*r*B ≤ (1+r^2)*E) (hu : 2*a^2*r*A ≤ E*(g+e*r))
    (hk : 1 ≤ k) (hm : k = 1 ∨ (1+k^2)*E ≤ 2*k*B) :
    8*3.14159265358979323846^2*A*k ≤ E*T^2*(g+e*k) := by
  have hkr := ratio hr he hc hk hm
  have hp : 0 < r := zero_lt_one.trans_le hr
  have kp := zero_le_one.trans hk
  have hgt : 0 ≤ E*g := mul_nonneg he.le (zero_le_one.trans hg)
  have h : 2*a^2*k*A ≤ E*(g+e*k) := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [mul_le_mul_of_nonneg_left hu kp, mul_le_mul_of_nonneg_left hkr hgt]
  have hpi : (2*(3.14159265358979323846:ℝ))^2 ≤ (a*T)^2 :=
    pow_le_pow_left₀ (by norm_num) (by linarith only [Real.pi_gt_d20,hT]) _
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg T),
    mul_le_mul_of_nonneg_right hpi (mul_nonneg hA kp)]

/-- Combine data bounds with an arbitrary finite collection of uncoupled oscillators.
The response matrix H may contain off-diagonal entries. -/
theorem oscillator {x v : ℝ → ι → ℝ} {s : ι → ℝ} {H : ι → ι → ℝ}
    {a c r L W g e T A B k : ℝ} (m d : ℝ)
    (hx : ∀ t i, HasDerivAt (fun z => x z i) (v t i) t)
    (hv : ∀ t i, HasDerivAt (fun z => v z i) (-s i*x t i) t)
    (ha : 0 < a) (hc : a ≤ c) (hr : 1 ≤ r) (hg : 1 ≤ g) (hb : r*a ≤ g*c)
    (hl : 0 < L) (hw : 0 < W) (he : 0 ≤ e) (hT : 2*Real.pi ≤ a*T)
    (bounds : ∀ i, a^2 ≤ s i ∧ s i ≤ (r*a)^2) (hn : Bounded H L)
    (budget : ∀ t, norm2 (v t) + stored s (x t) ≤ W)
    (split : ∀ t, Split H (x t) a c L W e)
    (hA : 0 ≤ A) (am : ∀ y, Envelope (reading H x m d) d y → A ≤ y)
    (bend : ∀ y, Smooth (reading H x m d) y → B ≤ y)
    (hk : 1 ≤ k) (hm : k = 1 ∨ (1+k^2)*(L*W) ≤ 2*k*B) :
    8*3.14159265358979323846^2*A*k ≤ (L*W)*T^2*(g+e*k) := by
  have rp : 0 < r := zero_lt_one.trans_le hr
  have amp : 2*a^2*r*A ≤ L*W*(g+e*r) := by
    rw [mul_comm (2*a^2*r)]
    apply (le_div_iff₀ (show 0 < 2*a^2*r by positivity)).mp
    apply am
    refine ⟨m, fun t => ?_⟩
    rw [reading, show m+d*t+pairing H (x t) (x t)/2-m-d*t =
      pairing H (x t) (x t)/2 by ring]
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact amplitude ha hc hl.le he hr hg hb hn (split t)
  have curv : 2*r*B ≤ (1+r^2)*(L*W) := by
    have h := bend _ (harmonicFamily m d hx hv ha (mul_pos rp ha) hl.le bounds hn budget)
    have q : factor a (r*a) * L * W = ((1+r^2)*(L*W)) / (2*r) := by
      unfold factor
      field_simp
    rw [q, le_div_iff₀ (by positivity)] at h
    linarith only [h]
  exact necessary ha hr hg (mul_pos hl hw) hA hT curv amp hk hm

/-- Lower energy from the two restrictions in the absence of diagonal leakage. -/
theorem combined {r E B w : ℝ} (hr : 1 ≤ r) (he : 0 ≤ E) (hw : 0 ≤ w)
    (hb : 2*r*B ≤ (1+r^2)*E) (ha : r*w ≤ E) :
    w*max w (2*B-w) ≤ E^2 := by
  have hp : 0 < r := zero_lt_one.trans_le hr
  have hu := (le_mul_of_one_le_left hw hr).trans ha
  rw [mul_max_of_nonneg _ _ hw]
  refine max_le ?_ ?_
  · nlinarith only [hu, he, hw]
  apply le_of_mul_le_mul_left _ hp
  have h : 0 ≤ r*E-w := by
    exact sub_nonneg.mpr (hu.trans (le_mul_of_one_le_left he hr))
  linarith only [mul_le_mul_of_nonneg_right hb hw,
    mul_nonneg (sub_nonneg.mpr ha) h]

theorem blocks {H : ι → ι → ℝ} {s x v : ι → ℝ} {a c L W e : ℝ}
    (fast : ι → Bool)
    (masses : ∀ i, (if fast i then c^2 else a^2) ≤ s i)
    (small : Bounded (fun i j => if fast i = fast j then H i j else 0) (e*L))
    (budget : norm2 v + stored s x ≤ W) : Split H x a c L W e := by
  let y := fun i => if fast i then (0:ℝ) else x i
  let z := fun i => if fast i then x i else (0:ℝ)
  have hy : ∀ i, x i = y i+z i := by
    intro i
    dsimp [y,z]
    split <;> simp
  have en : a^2 * norm2 y + c^2 * norm2 z ≤ stored s x := by
    simp only [norm2, stored, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have h := mul_le_mul_of_nonneg_right (masses i) (sq_nonneg (x i))
    cases u : fast i <;> simpa [y,z,u] using h
  have hv : 0 ≤ norm2 v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨y,z,hy, by linarith only [en,hv,budget], ?_⟩
  have hm : norm2 x = norm2 y + norm2 z := by
    simp only [norm2, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases u : fast i <;> simp [y,z,u]
  have hd : pairing (fun i j => if fast i = fast j then H i j else 0) x x =
      pairing H y y + pairing H z z := by
    simp only [pairing, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    cases u : fast i <;> cases w : fast j <;> simp [y,z,u,w]
  have h := small x x
  rw [hm,hd] at h
  linarith only [h]

theorem turn {A B L W g e T k : ℝ}
    (hl : 0 < L) (hw : 0 < W) (hA : 0 ≤ A) (hg : 1 ≤ g)
    (hk : 1 ≤ k) (hm : k = 1 ∨ (1+k^2)*(L*W) ≤ 2*k*B)
    (gap : (L*W)*T^2*(g+e*k) < 8*3.14159265358979323846^2*A*k)
    {x v : ℝ → ι → ℝ} {s : ι → ℝ} {H : ι → ι → ℝ}
    {a c r : ℝ} (m d : ℝ)
    (hx : ∀ t i, HasDerivAt (fun z => x z i) (v t i) t)
    (hv : ∀ t i, HasDerivAt (fun z => v z i) (-s i*x t i) t)
    (ha : 0 < a) (hc : a ≤ c) (hr : 1 ≤ r) (hb : r*a ≤ g*c)
    (he : 0 ≤ e) (hT : 2*Real.pi ≤ a*T)
    (bounds : ∀ i, a^2 ≤ s i ∧ s i ≤ (r*a)^2) (hn : Bounded H L)
    (budget : ∀ t, norm2 (v t) + stored s (x t) ≤ W)
    (split : ∀ t, Split H (x t) a c L W e)
    (am : ∀ y, Envelope (reading H x m d) d y → A ≤ y)
    (bend : ∀ y, Smooth (reading H x m d) y → B ≤ y) : False :=
  gap.not_ge (oscillator m d hx hv ha hc hr hg hb hl hw he hT bounds hn budget
    split hA am bend hk hm)

theorem flat {f : ℝ → ℝ} {y : ℝ} (h : BudgetLaw.Smooth f y) : 0 ≤ y := by
  obtain ⟨_,_,_,_,z⟩ := h
  exact (abs_nonneg _).trans (z 0)

theorem zero {A B a r g e : ℝ} (ha : 0 < a) (hr : 1 ≤ r)
    (h : 0 < A ∨ 0 < B) (u : 2*a^2*r*A ≤ 0*(g+e*r))
    (v : 2*r*B ≤ (1+r^2)*0) : False := by
  have hp := zero_lt_one.trans_le hr
  rcases h with p|p
  · linarith only [u,show 0 < 2*a^2*r*A by positivity]
  · linarith only [v,show 0 < 2*r*B by positivity]

end HierarchyLaw
