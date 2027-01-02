module

public import PhysicsCAS.DuoTransport
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace Cross.Duo

variable {K : Type*} [Field K] [CharZero K]

/-! If the middle coefficient were nonzero, both weights would
be constant along the two beams. The mixed derivative of that
coefficient would then forbid variation in one beam. -/

variable {D E : Op K} {a b c d e f x y : K}

theorem Settings.complement (s : Settings D E a 0 c d 0 f x y)
    (t : mid x y a 0 c d 0 f≠0) : E x=0 ∧ E y=0 ∧ a≠0 ∧ d≠0 := by
  have r : mid y x d 0 f a 0 c≠0 := by
    rw [show mid y x d 0 f a 0 c=mid x y a 0 c d 0 f from add_comm _ _]
    exact t
  have l := s.present t
  have m := s.exchange.present r
  exact ⟨(mul_eq_zero.mp (s.orthogonal t)).resolve_right l,
    (mul_eq_zero.mp (s.exchange.orthogonal r)).resolve_right m,l,m⟩

theorem Settings.cancel (s : Settings D E a 0 c d 0 f x y) :
    mid x y a 0 c d 0 f=0 := by
  by_contra t
  have r : mid x y c 0 a f 0 d≠0 := by
    unfold mid at *
    convert t using 1
    ring
  obtain ⟨ex,ey,_,_⟩ := s.complement t
  obtain ⟨dx,dy,_,nf⟩ := s.flip.complement r
  have u := s.silent
  have v := s.flip.silent
  simp only [dprod,dx,dy,ex,ey,zero_mul,zero_add] at u v
  have m := congrArg E u
  simp only [map_add,dprod,ex,ey,map_zero,←s.swap a,←s.swap d,s.da,s.dd,
    zero_mul,mul_zero,add_zero] at m
  have h : D a≠0 := by
    intro j
    rw [j,mul_zero,mul_zero,zero_add] at u
    have w := (mul_eq_zero.mp ((mul_eq_zero.mp u).resolve_left nf)).resolve_left s.ny
    exact (s.moves dx dy).elim (fun i => i j) (fun i => i w)
  have n : c*E f - f*E c=0 := by
    apply mul_right_cancel₀ (mul_ne_zero s.nx h)
    rw [zero_mul]
    linear_combination E f*u - f*m
  have Ec : E c=0 := by
    apply mul_left_cancel₀ t
    unfold mid
    rw [mul_zero]
    linear_combination c*v - y*d*n
  have Ef : E f=0 := by
    apply mul_left_cancel₀ t
    unfold mid
    rw [mul_zero]
    linear_combination f*v + x*a*n
  exact (s.flip.moves ex ey).elim (fun i => i Ec) (fun i => i Ef)

theorem Settings.no_middle (s : Settings D E a b c d e f x y) :
    b=0 ∧ e=0 ∧ mid x y a b c d e f=0 := by
  have l := s.transverse
  have r := s.exchange.transverse
  subst b e
  exact ⟨rfl,rfl,s.cancel⟩

end Cross.Duo
