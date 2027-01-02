module

public import PhysicsCAS.BeamDiagonal

/-! Exact sensor design on a union of closed windows. A chain proves the upper bound. N+1 disjoint open intervals force an unseen window for every choice of at most N extra times. -/
@[expose] public section
noncomputable section
namespace Beam
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 2300000

open scoped Classical

def Missing (S : Set ℝ) (a b : ℝ) := Gap a b ∧ ∀ t ∈ S, outsideGap a b t

def Upper (S : Set ℝ) (w : ℝ) := ∀ a b, Missing S a b → b-a≤w

def Barrier (S : Set ℝ) (N : ℕ) (w : ℝ) := ∀ F : Finset ℝ, F.card ≤ N →
  ∃ a b, Missing (S ∪ ↑F) a b ∧ b-a=w ∧ ∀ D : ℝ, 0<D → ∃ k E, Hidden a b D k E

def Placement (S : Set ℝ) (N : ℕ) (F : Finset ℝ) (w : ℝ) :=
  F.card ≤ N ∧ (∀ t ∈ F, t ∈ Icc (0:ℝ) 4) ∧ Upper (S ∪ ↑F) w

inductive Chain (S : Set ℝ) (w : ℝ) : ℝ → Prop
  | stop {x} : 4≤x+w → Chain S w x
  | link {x} (a b : ℝ) : a≤b → a≤x+w → Icc a b ⊆ S → Chain S w b → Chain S w x

inductive Pack (S : Set ℝ) (w : ℝ) : ℝ → ℕ → Prop
  | nil {x} : Pack S w x 0
  | slot {x N} (a b : ℝ) : x≤a → Gap a b → b-a=w →
      (∀ t ∈ S, outsideGap a b t) → Pack S w b N → Pack S w x (N+1)

variable {S : Set ℝ} {a b w x : ℝ} {N : ℕ}

theorem Chain.bound (u : Chain S w x) (m : Missing S a b) (l : x≤a) : b-a≤w := by
  induction u with
  | stop e => linarith [m.1.hi]
  | @link y i j k c t _ ih =>
    rcases le_or_gt b i with p|p
    · linarith
    have v : i≤a := (m.2 i (t (left_mem_Icc.mpr k))).resolve_right p.not_ge
    apply ih
    by_contra! bad
    have r : a<min j b := lt_min bad m.1.width
    obtain ⟨s,g,h⟩ := exists_between r
    have u := lt_min_iff.mp h
    rcases m.2 s (t ⟨v.trans g.le,u.1.le⟩) with z|z
    · exact g.not_ge z
    exact u.2.not_ge z

theorem Chain.upper (u : Chain S w 0) : Upper S w := fun _ _ m => u.bound m m.1.lo

theorem Pack.unseen (p : Pack S w x N) (F : Finset ℝ) (h : F.card<N) :
    ∃ a b, x≤a ∧ Missing (S ∪ ↑F) a b ∧ b-a=w := by
  induction p generalizing F with
  | nil => omega
  | @slot x m a b i g z u _ ih =>
    by_cases v : ∀ t ∈ F, outsideGap a b t
    · exact ⟨a,b,i,⟨g,fun t ht => ht.elim (u t) (v t)⟩,z⟩
    push Not at v
    obtain ⟨t,ht,bad⟩ := v
    have r := Finset.card_lt_card (Finset.erase_ssubset ht)
    obtain ⟨l,k,c,⟨d,e⟩,q⟩ := ih (F.erase t) (by omega)
    refine ⟨l,k,i.trans (g.width.le.trans c),⟨d,?_⟩,q⟩
    intro s hs
    rcases hs with f|f
    · exact e s (Or.inl f)
    by_cases a : s=t
    · subst s
      exact Or.inl ((lt_of_not_ge (fun ht => bad (.inr ht))).le.trans c)
    exact e s (Or.inr (Finset.mem_erase.mpr ⟨a,f⟩))

theorem Pack.lower (p : Pack S w 0 (N+1)) : Barrier S N w := by
  intro F h
  obtain ⟨a,b,_,m,v⟩ := p.unseen F (by omega)
  exact ⟨a,b,m,v,fun _ p => m.1.hide p⟩

theorem Barrier.test (t : Barrier S N w) (F : Finset ℝ) (h : F.card≤N)
    {D : ℝ} (p : 0<D) : Ambiguous (S ∪ ↑F) D := by
  obtain ⟨a,b,g,_⟩ := t F h
  exact (coverage p).mpr ⟨a,b,g⟩

theorem Barrier.optimal (t : Barrier S N w) {F : Finset ℝ}
    {u : ℝ} (v : Placement S N F u) : w≤u := by
  obtain ⟨a,b,g,r,_⟩ := t F v.1
  exact r.ge.trans (v.2.2 a b g)

theorem Upper.exact (z : Upper S 0) : ¬ Room S := by
  rintro ⟨a,b,g,v⟩
  linarith [z a b ⟨g,v⟩,g.width]

theorem sensor {F : List ℝ} (t : ℝ) (a : t ∈ F) :
    Icc t t ⊆ S ∪ (↑F.toFinset : Set ℝ) := by
  simpa only [Icc_self,singleton_subset_iff] using
    (show t ∈ S ∪ (↑F.toFinset : Set ℝ) from .inr (List.mem_toFinset.mpr a))

end Beam
