module

public import PhysicsCAS.CrossSeries
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1200000
@[expose] public section
noncomputable section
namespace Cross

variable {K : Type*} [Field K] [CharZero K]

/-! The derivatives of the two endpoint coefficients rule out
unequal degrees. The shared scalar cannot absorb this obstruction. -/

namespace Series

variable {F : Frame K} {r t : ℕ} {A B Q : Coeff K} {s : K}

theorem Represents.flat (a : Beam F r A) (b : Beam F t B)
    (m : Moving F (r+t) Q) (h : Represents Q A B s)
    (p : 0<r) (q : 0<t) : Fixed F s := by
  have n := nonzero m.p
  exact ⟨still_scale (h.trailing a b) (nonzero m.q)
      (a.start r p.ne') (b.start t q.ne') (m.start _ (by omega)),
    still_scale h.leading n (a.last 0 p.ne) (b.last 0 q.ne) (m.last _ (by omega)),
    still_scale h.leading n (a.left 0) (b.left 0) (m.left 0),
    still_scale h.leading n (a.right 0) (b.right 0) (m.right 0)⟩

theorem Represents.front (a : Beam F r A) (b : Beam F t B)
    (h : Represents Q A B s) (i : Fixed F s) (j : ℕ) :
    F.u (A 0)*B j+F.u (B 0)*A j=s*F.u (Q j) := by
  rw [←Series.front a b,h.match_at,dprod,i.u,zero_mul,zero_add]

theorem Represents.back (a : Beam F r A) (b : Beam F r B)
    (h : Represents Q A B s) (i : Fixed F s) (j : ℕ) :
    F.v (A r)*B j+F.v (B r)*A j=s*F.v (Q (r+j)) := by
  rw [←Series.back a b,h.match_at,dprod,i.v,zero_mul,zero_add]

theorem Represents.no_shorter (a : Beam F r A) (b : Beam F t B)
    (m : Moving F (r+t) Q) (h : Represents Q A B s)
    (p : 0<r) (q : 0<t) : ¬r<t := by
  intro lt
  have f := h.flat a b m p q
  obtain ⟨x,y⟩ := mul_ne_zero_iff.mp
    (show A r*B t≠0 by rw [h.trailing a b]; exact mul_ne_zero h.nz (nonzero m.q))
  have j := h.front a b f t
  rw [a.bound t lt,m.start t q.ne',mul_zero,mul_zero,add_zero] at j
  have z := (mul_eq_zero.mp j).resolve_right y
  have k := h.front a b f r
  rw [z,m.start r p.ne',zero_mul,mul_zero,zero_add] at k
  have w := (mul_eq_zero.mp k).resolve_right x
  have e := h.front a b f 0
  rw [z,w,zero_mul,zero_mul,zero_add] at e
  exact mul_ne_zero h.nz m.p e.symm

theorem equal (a : Beam F r A) (b : Beam F t B)
    (m : Moving F (r+t) Q) (h : Represents Q A B s)
    (p : 0<r) (q : 0<t) : r=t :=
  le_antisymm (le_of_not_gt (h.flip.no_shorter b a (by rwa [Nat.add_comm]) q p))
    (le_of_not_gt (h.no_shorter a b m p q))

end Series

end Cross
