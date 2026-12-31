module

public import PhysicsCAS.Matching
public import Mathlib.Data.Fintype.Order

/-! Isotonic interpolation on finite observations, including repeated inputs.
A forbidden pair per orientation is enough even for discontinuous laws. -/
@[expose] public section
noncomputable section
namespace IsotoneFit

variable {X I : Type*}

def Preserves (r : X → X → Prop) (f : X → ℝ) :=
  ∀ x y, r x y → f x ≤ f y

/-- A global extension is the supremum of predecessor lower endpoints
and the common floor. No metric or continuity assumption is needed. -/
theorem extension [Finite I] [Nonempty I] (r : X → X → Prop)
    (refl : ∀ x, r x x) (tr : ∀ x y z, r x y → r y z → r x z)
    (x : I → X) (l h : I → ℝ) (floor : ℝ) (low : ∀ i, floor ≤ l i) :
    (∃ f, Preserves r f ∧ (∀ v, floor ≤ f v) ∧ ∀ i, l i ≤ f (x i) ∧ f (x i) ≤ h i) ↔
      ∀ i j, r (x i) (x j) → l i ≤ h j := by
  classical
  constructor
  · rintro ⟨f,mono,_,bounds⟩ i j ij
    exact (bounds i).1.trans ((mono _ _ ij).trans (bounds j).2)
  intro ok
  let g (v : X) (i : I) := if r (x i) v then l i else floor
  have sub (v : X) (i : I) : g v i ≤ ⨆ j, g v j := le_ciSup (Finite.bddAbove_range _) i
  refine ⟨fun v => ⨆ j, g v j, ?_, ?_, ?_⟩
  · intro u v uv
    refine ciSup_le fun i => le_trans ?_ (sub v i)
    dsimp only [g]
    split_ifs with a b c
    · exact le_rfl
    · exact (b (tr _ _ _ a uv)).elim
    · exact low i
    · exact le_rfl
  · intro v
    obtain ⟨i⟩ := ‹Nonempty I›
    exact le_trans (by dsimp only [g]; split <;> simp [low]) (sub v i)
  · intro i
    constructor
    · simpa only [g,ite_eq_left (refl (x i))] using sub (x i) i
    · refine ciSup_le fun j => ?_
      dsimp only [g]
      split
      · exact ok _ _ ‹_›
      · exact (low i).trans (ok _ _ (refl _))

theorem ratio {a b t : ℝ} (ha : 0<a) (hb : 0<b) :
    (a-b)/(a+b) ≤ t ↔ a*(1-t) ≤ b*(1+t) := by
  rw [div_le_iff₀ (add_pos ha hb)]
  constructor <;> intro h <;> linarith

/-- For fixed input positions the sharp relative output error is the
largest positive directed violation. Equality is feasible. -/
theorem output [Finite I] [Nonempty I] (r : X → X → Prop)
    (refl : ∀ x, r x x) (tr : ∀ x y z, r x y → r y z → r x z)
    (x : I → X) (a : I → ℝ) (pos : ∀ i, 0<a i) {t : ℝ} (lt : t<1) :
    (∃ f, Preserves r f ∧ (∀ v, 0 ≤ f v) ∧
        ∀ i, a i*(1-t) ≤ f (x i) ∧ f (x i) ≤ a i*(1+t)) ↔
      ∀ i j, r (x i) (x j) → (a i-a j)/(a i+a j) ≤ t := by
  rw [extension r refl tr x (fun i => a i*(1-t)) (fun i => a i*(1+t)) 0
    (fun i => mul_nonneg (pos i).le (sub_nonneg.mpr lt.le))]
  simp only [ratio (pos _) (pos _)]

/-- Choose a strict order inside real intervals. The relation is already
transitive, so every inequality in its transitive closure has positive slack.
The lower output endpoints will supply a strictly ordered score. -/
theorem chooseStrict [Fintype I] [Nonempty I] (r : I → I → Prop)
    (tr : ∀ i j k, r i j → r j k → r i k)
    (l h score : I → ℝ) (ok : ∀ i, l i ≤ h i)
    (height : ∀ i j, r i j → score j < score i)
    (apart : ∀ i j, r i j → l j < h i) :
    ∃ y : I → ℝ, (∀ i, l i ≤ y i ∧ y i ≤ h i) ∧ ∀ i j, r i j → y j < y i := by
  classical
  let rate (p : I × I) : ℝ :=
    if r p.1 p.2 then (h p.1-l p.2)/(score p.1-score p.2) else 1
  let δ := Finset.univ.inf' Finset.univ_nonempty rate
  have pos : 0<δ := by
    apply (Finset.lt_inf'_iff _).mpr
    rintro ⟨i,j⟩ _
    dsimp only [rate]
    split
    · exact div_pos (sub_pos.mpr (apart _ _ ‹_›)) (sub_pos.mpr (height _ _ ‹_›))
    · exact zero_lt_one
  let s (i : I) := Finset.univ.filter (fun j => i=j ∨ r i j)
  have mem (i : I) : i ∈ s i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl rfl⟩
  have ne (i : I) : (s i).Nonempty := ⟨i,mem i⟩
  let lower (i : I) := l i - δ*score i
  let b (i : I) := (s i).sup' (ne i) lower
  refine ⟨fun i => δ*score i + b i,?_,?_⟩
  · intro i
    constructor
    · have hv : l i - δ*score i ≤ b i := Finset.le_sup' lower (mem i)
      linarith
    have maxle : b i ≤ h i - δ*score i := by
      apply Finset.sup'_le
      intro j hj
      dsimp only [lower]
      rcases (Finset.mem_filter.mp hj).2 with eq|edge
      · subst j
        linarith [ok i]
      have e : δ ≤ rate (i,j) := Finset.inf'_le rate (Finset.mem_univ _)
      simp only [rate,ite_eq_left edge] at e
      have g := (le_div_iff₀ (sub_pos.mpr (height i j edge))).mp e
      linarith
    linarith
  · intro i j ij
    have cover : s j ⊆ s i := by
      intro k hk
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,Or.inr ?_⟩
      rcases (Finset.mem_filter.mp hk).2 with eq|e
      · exact eq ▸ ij
      · exact tr _ _ _ ij e
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (height _ _ ij) pos)
      (Finset.sup'_mono lower cover (ne j))

variable {D : Type*}

/-- Contract one input coordinate at a time while preserving absence
of a forced violating pair. This step also works for signed data. -/
theorem chooseBoxes [Fintype I] [Nonempty I] [Fintype D]
    (l h : I → D → ℝ) (a b : I → ℝ)
    (bounds : ∀ i k, l i k ≤ h i k) (out : ∀ i, a i ≤ b i)
    (ok : ∀ i j, (∀ k, h i k ≤ l j k) → a i ≤ b j) :
    ∃ x : I → D → ℝ, (∀ i k, l i k ≤ x i k ∧ x i k ≤ h i k) ∧
      ∀ i j, (∀ k, x i k ≤ x j k) → a i ≤ b j := by
  classical
  suffices step : ∀ s : Finset D, ∃ x : I → D → ℝ,
        (∀ i k, l i k ≤ x i k ∧ x i k ≤ h i k) ∧
        ∀ i j, (∀ k, if k ∈ s then x i k ≤ x j k else h i k ≤ l j k) → a i ≤ b j by
    simpa using step Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨l,fun i k => ⟨le_rfl,bounds i k⟩,by simpa using ok⟩
  | @insert k s fresh ih =>
    obtain ⟨x,inside,valid⟩ := ih
    let r (i j : I) := b j < a i ∧ ∀ d, d ≠ k →
      if d ∈ s then x i d ≤ x j d else h i d ≤ l j d
    have tr : ∀ i j m, r i j → r j m → r i m := by
      intro i j m p q
      refine ⟨q.1.trans_le ((out j).trans p.1.le),?_⟩
      intro d hd
      have e := p.2 d hd
      have g := q.2 d hd
      by_cases ds : d ∈ s
      · simp only [ds,ite_true] at e g ⊢
        exact e.trans g
      · simp only [ds,ite_false] at e g ⊢
        exact e.trans ((bounds _ _).trans g)
    have slack : ∀ i j, r i j → l j k < h i k := by
      intro i j ij
      apply lt_of_not_ge
      intro e
      apply (not_le.mpr ij.1)
      refine valid i j fun d => ?_
      by_cases hd : d=k
      · simpa [hd,fresh] using e
      · exact ij.2 d hd
    obtain ⟨y,within,invert⟩ := chooseStrict r tr (fun i => l i k) (fun i => h i k)
      a (fun i => bounds i k) (fun _ j ij => (out j).trans_lt ij.1) slack
    refine ⟨fun i d => if d=k then y i else x i d,?_,?_⟩
    · intro i d
      by_cases e : d=k
      · simpa [e] using within i
      · simpa [e] using inside i d
    · intro i j le
      apply le_of_not_gt
      intro gt
      have xy : y i ≤ y j := by simpa using le k
      apply not_lt.mpr xy
      exact invert _ _ ⟨gt,fun d ne => by simpa [ne] using le d⟩

/-- A graph of a single globally isotone function meets each box if
and only if no ordered pair of boxes forces a strict output reversal. -/
theorem boxes [Fintype I] [Nonempty I] [Fintype D]
    (l h : I → D → ℝ) (a b : I → ℝ)
    (bounds : ∀ i k, l i k ≤ h i k) (out : ∀ i, a i ≤ b i) :
    (∃ x : I → D → ℝ, (∀ i k, l i k ≤ x i k ∧ x i k ≤ h i k) ∧
      ∃ f : (D → ℝ) → ℝ, Monotone f ∧ ∀ i, a i ≤ f (x i) ∧ f (x i) ≤ b i) ↔
      ∀ i j, (∀ k, h i k ≤ l j k) → a i ≤ b j := by
  constructor
  · rintro ⟨x,hx,f,m,v⟩ i j ij
    exact (v i).1.trans ((m (show x i ≤ x j from fun k =>
      (hx i k).2.trans ((ij k).trans (hx j k).1))).trans (v j).2)
  intro ok
  obtain ⟨x,hx,c⟩ := chooseBoxes l h a b bounds out ok
  let floor := Finset.univ.inf' Finset.univ_nonempty a
  have bot (i : I) : floor ≤ a i := Finset.inf'_le a (Finset.mem_univ i)
  obtain ⟨f,m,_,v⟩ := (extension (· ≤ ·) (fun _ => le_rfl)
    (fun _ _ _ => le_trans) x a b floor bot).mpr (fun i j e => c i j e)
  exact ⟨x,hx,f,fun _ _ e => m _ _ e,v⟩

/-- A real observation in [l,h] corrected by at most a fraction t
is inside the expanded union. A point in the intersection is available
for every observation. -/
theorem sandwich {l h a b t : ℝ} (la : l≤a) (ah : a≤h) (ht : 0≤t) (lt : t≤1) :
    (a*(1-t) ≤ b ∧ b ≤ a*(1+t) → l*(1-t) ≤ b ∧ b ≤ h*(1+t)) ∧
    (h*(1-t) ≤ b ∧ b ≤ l*(1+t) → a*(1-t) ≤ b ∧ b ≤ a*(1+t)) := by
  have h₁ := mul_le_mul_of_nonneg_right la (sub_nonneg.mpr lt)
  have h₂ := mul_le_mul_of_nonneg_right ah (sub_nonneg.mpr lt)
  have h₃ := mul_le_mul_of_nonneg_right la (by linarith : 0≤1+t)
  have h₄ := mul_le_mul_of_nonneg_right ah (by linarith : 0≤1+t)
  exact ⟨fun e => ⟨h₁.trans e.1,e.2.trans h₄⟩,fun e => ⟨h₂.trans e.1,e.2.trans h₃⟩⟩

abbrev Direction (p : Bool) (x y : ℝ) : Prop := if p then x≤y else y≤x

def Law (p q : Bool) (f : ℝ → ℝ → ℝ) :=
  ∀ x y u v, Direction p x u → Direction q y v → f x y ≤ f u v

abbrev Before (p : Bool) (l h : I → ℚ) (i j : I) : Prop :=
  if p then h i ≤ l j else h j ≤ l i

theorem before {p : Bool} {l h : I → ℚ} {a : I → ℝ}
    (inside : ∀ i, (l i:ℝ) ≤ a i ∧ a i ≤ (h i:ℝ))
    {i j : I} (ord : Before p l h i j) : Direction p (a i) (a j) := by
  cases p <;> simp only [Before,Direction,Bool.false_eq_true,ite_false,ite_true] at *
  · exact (inside j).2.trans (le_trans (by exact_mod_cast ord) (inside i).1)
  · exact (inside i).2.trans (le_trans (by exact_mod_cast ord) (inside j).1)

/-- Uniform exclusion from rational enclosures. In a violating ordered
pair the first output exceeds the second for *every* choice of values. -/
theorem exclude (l h : I → Fin 3 → ℚ) (i j : Bool → Bool → I)
    (cert : ∀ p q, Before p (fun k => l k 0) (fun k => h k 0) (i p q) (j p q) ∧
        Before q (fun k => l k 1) (fun k => h k 1) (i p q) (j p q) ∧
        h (j p q) 2 < l (i p q) 2)
    (a : I → Fin 3 → ℝ) (inside : ∀ k u, (l k u:ℝ) ≤ a k u ∧ a k u ≤ (h k u:ℝ)) :
    ¬ ∃ p q f, Law p q f ∧ ∀ k, f (a k 0) (a k 1) = a k 2 := by
  rintro ⟨p,q,f,law,fit⟩
  obtain ⟨u,v,w⟩ := cert p q
  have m := law _ _ _ _ (before (fun k => inside k 0) u) (before (fun k => inside k 1) v)
  rw [fit,fit] at m
  have e : (h (j p q) 2:ℝ) < (l (i p q) 2:ℝ) := by exact_mod_cast w
  exact (not_lt.mpr ((inside _ _).1.trans (m.trans (inside _ _).2))) e

/-- A radius for which all four signed laws are impossible, even if
every coordinate of every observation moves independently. -/
theorem excludeRelative (l h : I → Fin 3 → ℚ) (r : ℚ)
    (i j : Bool → Bool → I) (small : 0≤r ∧ r<1)
    (cert : ∀ p q, Before p (fun k => l k 0*(1-r)) (fun k => h k 0*(1+r)) (i p q) (j p q) ∧
        Before q (fun k => l k 1*(1-r)) (fun k => h k 1*(1+r)) (i p q) (j p q) ∧
        h (j p q) 2*(1+r) < l (i p q) 2*(1-r))
    (a v : I → Fin 3 → ℝ) (inside : ∀ k u, (l k u:ℝ) ≤ a k u ∧ a k u ≤ (h k u:ℝ))
    (change : ∀ k u, a k u*(1-r) ≤ v k u ∧ v k u ≤ a k u*(1+r)) :
    ¬ ∃ p q f, Law p q f ∧ ∀ k, f (v k 0) (v k 1) = v k 2 := by
  refine exclude (fun k u => l k u*(1-r)) (fun k u => h k u*(1+r)) i j cert v ?_
  intro k u
  have sr : 0 ≤ (r:ℝ) := by exact_mod_cast small.1
  have tr : (r:ℝ) ≤ 1 := by exact_mod_cast small.2.le
  push_cast
  exact (sandwich (inside k u).1 (inside k u).2 sr tr).1 (change k u)

/-- The fitted inputs include the sign of each coordinate, so ordinary
product order is sufficient. The resulting map is defined on all of ℝ^D. -/
theorem interpolate [Fintype I] [Nonempty I] (x : I → D → ℚ) (y : I → ℚ)
    (ok : ∀ i j, (∀ k, x i k ≤ x j k) → y i ≤ y j) :
    ∃ f : (D → ℝ) → ℝ, Monotone f ∧ ∀ i, f (fun k => (x i k:ℝ)) = (y i:ℝ) := by
  let xr (i : I) (k : D) := (x i k:ℝ)
  let yr (i : I) := (y i:ℝ)
  let floor := Finset.univ.inf' Finset.univ_nonempty yr
  have bot (i : I) : floor ≤ yr i := Finset.inf'_le yr (Finset.mem_univ i)
  have good : ∀ i j, xr i ≤ xr j → yr i ≤ yr j := by
    intro i j e
    have v := ok i j (fun k => by
      have hk : (x i k:ℝ) ≤ (x j k:ℝ) := e k
      exact_mod_cast hk)
    dsimp only [yr]
    exact_mod_cast v
  obtain ⟨f,m,_,v⟩ := (extension (· ≤ ·) (fun _ => le_rfl)
    (fun _ _ _ => le_trans) xr yr yr floor bot).mpr good
  exact ⟨f,fun _ _ e => m _ _ e,fun i => le_antisymm (v i).2 (v i).1⟩

end IsotoneFit
