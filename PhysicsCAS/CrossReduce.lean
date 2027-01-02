module

public import PhysicsCAS.CrossModes
public import PhysicsCAS.CrossPairs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1200000
@[expose] public section
noncomputable section
namespace Cross

variable {K : Type*} [Field K] [CharZero K]

/-! Once interior modes are eliminated, compress the three remaining
coefficients to a spin-two calculation. -/

namespace Series

variable {F : Frame K} {r t : ℕ} {A B Q : Coeff K} {s : K}

def ends (r : ℕ) (A : Coeff K) : Ray K := ⟨A 0,0,A r⟩
def triple (r : ℕ) (Q : Coeff K) : Sky K := ⟨Q 0,0,Q r,0,Q (r+r)⟩

theorem field (p : 0<r) (a : Beam F r A) : Maxwell F (ends r A) :=
  Maxwell.flat ⟨a.last 0 p.ne,a.left _,a.right _⟩
    ⟨a.start r p.ne',a.left _,a.right _⟩

theorem compress (p : 0<r) (m : Moving F (r+r) Q) : Travel F (triple r Q) :=
  ⟨m.p,m.q,m.last 0 (by omega),m.start _ (by omega),
    m.left _,m.right _,m.left _,m.right _,Fixed.zero F,
    ⟨m.start r p.ne',m.last r (by omega),m.left _,m.right _⟩,Fixed.zero F⟩

theorem reduce (a : Beam F r A) (b : Beam F r B)
    (m : Moving F (r+r) Q) (h : Represents Q A B s)
    (p : 0<r) : Match (triple r Q) (ends r A) (ends r B) s := by
  have e := (endpoints a b m h p).1
  exact ⟨h.nz,h.leading,by simp [ends,triple],
    by simp only [ends,triple,mul_zero,add_zero,←center e p,h.match_at],
    by simp [ends,triple],h.trailing a b⟩

theorem necessary (a : Beam F r A) (b : Beam F r B)
    (m : Moving F (r+r) Q) (h : Represents Q A B s)
    (p : 0<r) : Ends (r+r) Q ∧ Roots F (triple r Q) := by
  obtain ⟨x,y⟩ := endpoints a b m h p
  have u := compress p m
  have g := reduce a b m h p
  refine ⟨?_,g.roots u (field p a) (field p b)⟩
  intro j n l
  by_cases k : j=r
  · rw [k]
    exact (rigid u (field p a) (field p b) g).pure.2.1
  exact (mul_eq_zero.mp (show s*Q j=0 by rw [←h.match_at,no_other x y p j n l k])).resolve_left h.nz

theorem arbitrary (p : 0<r) (q : 0<t) (a : Beam F r A) (b : Beam F t B)
    (m : Moving F (r+t) Q) (h : Represents Q A B s) :
    r=t ∧ Fixed F s ∧ Ends r A ∧ Ends t B ∧ Ends (r+t) Q ∧ Roots F (triple r Q) := by
  obtain rfl := equal a b m h p q
  obtain ⟨e,f⟩ := endpoints a b m h p
  exact ⟨rfl,h.flat a b m p p,e,f,necessary a b m h p⟩

end Series

end Cross
