module

public import PhysicsCAS.CrossFlip
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1200000
@[expose] public section
noncomputable section
namespace Cross

variable {K : Type*} [Field K] [CharZero K]

/-! Distinguishability for a pair of shared-scalar squares.
At any positive profile degree cap the sharp sampling threshold
is the same as for full profile interpolation, in both directions. -/

open Polynomial

variable {L : Type*} [Field L] [CharZero L]

def input (ι : L →+* K) (u v k m n : K) (p q : L[X]) : Sky K :=
  ⟨p.eval₂ ι u,k,m,n,q.eval₂ ι v⟩

def Decides (F : Frame K) (ι : L →+* K) (u v : K)
    (s t : Finset L) (a b : L → ℕ) (d e : ℕ) :=
  ∀ k m n, Fixed F k → Fixed F m → Fixed F n →
    ∀ p q r w : L[X],
      p.natDegree ≤ d → q.natDegree ≤ e → r.natDegree ≤ d → w.natDegree ≤ e →
      Same s a p r → Same t b q w →
      (Pair F (input ι u v k m n p q) ↔ Pair F (input ι u v k m n r w))

variable {F : Frame K} {i u v : K} {ι : L →+* K}
  {s t : Finset L} {a b : L → ℕ} {d e : ℕ}

omit [CharZero L] in
theorem Decides.flip (h : Decides F ι u v s t a b d e) :
    Decides F.flip ι v u t s b a e d := by
  intro k m n x y z p q r w p1 q1 r1 w1 j l
  exact (flip_iff (Q:=input ι u v n m k q p)).trans
    ((h n m k z.flip y.flip x.flip q p w r q1 p1 w1 r1 l j).trans flip_iff.symm)

theorem Decides.necessary (h : Decides F ι u v s t a b d e)
    (f : Fixed F i) (j : i^2= -1) (r : HasRoots K)
    (x : RightMoving F u) (y : LeftMoving F v)
    (p : F.u u ≠ 0) (q : F.v v ≠ 0) (l : ∀ z, Fixed F (ι z))
    (ns : t.Nonempty) (pos : 1 ≤ d) : e < capacity t b := by
  by_contra! z
  let g := invisibleTerm t b
  have n : g.natDegree≠0 := term_pos b ns
  obtain ⟨w,i1⟩ := r u
  obtain ⟨c,i2⟩ := r (g.eval₂ ι v)
  have first : RightMoving F w :=
    ⟨root_lock _ i1 x.1,root_lock _ i1 x.2.1,root_lock _ i1 x.2.2⟩
  have last : LeftMoving F c :=
    ⟨root_lock _ i2 (silent (fun a => (l a).u) y.1 _),
      root_lock _ i2 (silent (fun a => (l a).l) y.2.1 _),
      root_lock _ i2 (silent (fun a => (l a).r) y.2.2 _)⟩
  have g1 : F.u w ≠ 0 := by
    intro m
    exact p (by rw [←i1,dsq,m,mul_zero])
  have g2 : F.v c ≠ 0 := by
    intro m
    exact vary (fun a => (l a).v) q n (by rw [←i2,dsq,m,mul_zero])
  have rank := ranks f j first last g1 g2
  have lo := rank.2.1.2.2.2.pair
  have hi := rank.2.2.2.2.2.1
  have known : (1-X:L[X]).natDegree ≤ d :=
    (natDegree_sub_le _ _).trans (by simpa using pos)
  have four : Fixed F 4 := by constructor <;> apply dn
  have w1 : (4:L[X]).natDegree≤e := by simp
  have w2 : (4+g).natDegree≤e :=
    (natDegree_add_le _ _).trans (max_le w1 (by simpa [g,term_degree] using z))
  have m := h 0 4 0 (Fixed.zero F) four (Fixed.zero F) (1-X) 4 (1-X) (4+g)
    known w1 known w2 (fun _ _ _ _ => rfl) (by
      intro a m k r
      rw [iterate_map_add,eval_add,show (derivative^[k] g).eval a=0 from term_zero _ _ m r,
        add_zero])
  have eq1 : input ι u v 0 4 0 (1-X) 4=hidden w 0 := by
    simp [input,hidden,i1]
  have eq2 : input ι u v 0 4 0 (1-X) (4+g)=hidden w c := by
    simp [input,hidden,i1,i2]
  rw [eq1,eq2] at m
  exact hi (m.mp lo)

theorem sampling (F : Frame K) (i : K) (f : Fixed F i) (j : i^2= -1)
    (r : HasRoots K) (u v : K) (x : RightMoving F u) (y : LeftMoving F v)
    (p : F.u u ≠ 0) (q : F.v v ≠ 0)
    (ι : L →+* K) (l : ∀ z, Fixed F (ι z))
    (s t : Finset L) (a b : L → ℕ) (d e : ℕ) (g : s.Nonempty) (h : t.Nonempty)
    (d1 : 1≤d) (e1 : 1≤e) :
    Decides F ι u v s t a b d e ↔ d < capacity s a ∧ e < capacity t b := by
  constructor
  · intro k
    exact ⟨k.flip.necessary f.flip j r ⟨y.1,y.2.2,y.2.1⟩ ⟨x.1,x.2.2,x.2.1⟩ q p (fun z => (l z).flip) g e1,
      k.necessary f j r x y p q l h d1⟩
  rintro ⟨m,n⟩ k o z _ _ _ v1 v2 w1 w2 a1 a2 b1 b2 t1 t2
  rw [same_unique t1 (a1.trans_lt m) (b1.trans_lt m),
    same_unique t2 (a2.trans_lt n) (b2.trans_lt n)]

end Cross
