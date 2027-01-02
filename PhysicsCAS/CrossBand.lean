module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1200000
@[expose] public section
noncomputable section
namespace Cross

variable {K : Type*} [Field K] [CharZero K]

/-! A radius test for groups of closed scalar intervals. The observations
are rational. The hidden common value and the extra tolerance are real. -/

inductive Channel | plus | minus | xz | yz | zz
  deriving DecidableEq, Repr

inductive Cut | free | plus | minus | pure
  deriving DecidableEq, Repr

structure Band where
  channel : Channel
  im : Bool
  site : ℚ
  lo : ℚ
  hi : ℚ
  deriving DecidableEq, Repr

abbrev Key := Channel × Bool × ℚ

/-- A fixed component has one key. Profiles use light-cone coordinates. -/
def group (c : Cut) (r : Band) : Key :=
  (r.channel,r.im,match r.channel with
    | .plus => if c = .plus then 0 else r.site
    | .minus => if c = .minus then 0 else r.site
    | _ => 0)

def background : Channel → Bool
  | .plus | .minus => false
  | _ => true

def pinned (c : Cut) (j : Key) : Bool := decide (c=.pure) && background j.1

def gap (c : Cut) (a b : Band) : ℚ :=
  if group c a = group c b then (a.lo-b.hi)/2 else 0

def required (c : Cut) (a : Band) : ℚ :=
  if pinned c (group c a) then max a.lo (-a.hi) else 0

def peak (l : List ℚ) := l.foldr max 0

def cost (c : Cut) (l : List Band) :=
  peak (l.map fun a => max (required c a) (peak (l.map fun b => gap c a b)))

def Inside (d x : ℝ) (a : Band) := (a.lo:ℝ)-d ≤ x ∧ x ≤ (a.hi:ℝ)+d

def Available (c : Cut) (l : List Band) (d : ℝ) :=
  0≤d ∧ ∃ f : Key → ℝ, (∀ j, pinned c j → f j=0) ∧
    ∀ a∈l, Inside d (f (group c a)) a

variable {l : List Band} {d : ℝ} {c : Cut}

theorem peak_le (a : List ℚ) : (peak a : ℝ) ≤ d ↔ 0≤d ∧ ∀ x∈a, (x:ℝ) ≤ d := by
  induction a with
  | nil => simp [peak]
  | cons b a h =>
    change ((max b (peak a) : ℚ) : ℝ) ≤ d ↔ _
    simp only [Rat.cast_max,max_le_iff,h,List.forall_mem_cons]
    tauto

def Limits (c : Cut) (l : List Band) (d : ℝ) :=
  0≤d ∧ ∀ a∈l, (pinned c (group c a) → Inside d 0 a) ∧
    ∀ b∈l, group c a=group c b → (a.lo:ℝ)-d≤(b.hi:ℝ)+d

theorem limits : (cost c l : ℝ) ≤ d ↔ Limits c l d := by
  simp only [cost,peak_le,List.forall_mem_map,Rat.cast_max,max_le_iff,Limits]
  constructor
  · rintro ⟨h,g⟩
    refine ⟨h,fun a m => ⟨?_,?_⟩⟩
    · intro p
      have k := (g a m).1
      rw [required,ite_eq_left p,Rat.cast_max,Rat.cast_neg,max_le_iff] at k
      exact ⟨by linarith [k.1],by linarith [k.2]⟩
    intro b n e
    have k := (g a m).2.2 b n
    rw [gap,ite_eq_left e] at k
    push_cast at k
    linarith
  rintro ⟨h,g⟩
  refine ⟨h,fun a m => ⟨?_,h,?_⟩⟩
  · rw [required]
    split
    · rename_i k
      obtain ⟨x,y⟩ := (g a m).1 k
      rw [Rat.cast_max,Rat.cast_neg,max_le_iff]
      exact ⟨by linarith,by linarith⟩
    simpa using h
  intro b n
  rw [gap]
  split
  · rename_i e
    push_cast
    linarith [(g a m).2 b n e]
  simpa using h

theorem together (g : Limits c l d) (j : Key) :
    ∃ x : ℝ, (pinned c j → x=0) ∧ ∀ a∈l, group c a = j → Inside d x a := by
  by_cases k : pinned c j
  · exact ⟨0,fun _ => rfl,fun a m p => (g.2 a m).1 (p.symm ▸ k)⟩
  let rows := {a : Band | a∈l ∧ group c a=j}
  let low (a : Band) := (a.lo:ℝ)-d
  have fin : (low '' rows).Finite :=
    ((List.finite_toSet l).subset (show rows ⊆ {a | a∈l} from fun _ p => p.1)).image low
  refine ⟨sSup (low '' rows),fun p => (k p).elim,?_⟩
  intro a m p
  have e : low a ∈ low '' rows := ⟨a,⟨m,p⟩,rfl⟩
  refine ⟨le_csSup fin.bddAbove e,csSup_le ⟨_,e⟩ ?_⟩
  rintro _ ⟨b,⟨n,r⟩,rfl⟩
  exact (g.2 b n).2 a m (r.trans p.symm)

theorem threshold : Available c l d ↔ (cost c l : ℝ) ≤ d := by
  rw [limits]
  constructor
  · rintro ⟨h,f,u,v⟩
    refine ⟨h,fun a m => ⟨fun p => by rw [←u _ p]; exact v a m,?_⟩⟩
    intro b n e
    exact (v a m).1.trans (by rw [e]; exact (v b n).2)
  intro h
  choose f u v using together h
  exact ⟨h.1,f,u,fun a m => v _ a m rfl⟩

end Cross
