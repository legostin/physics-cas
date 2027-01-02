module

public import PhysicsCAS.AxialActive
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1800000
@[expose] public section
noncomputable section
namespace Cross.Axial

variable {K : Type*} [Field K] [CharZero K]

/-! The orthogonality equation supplies a stationary product.
This forces both profile speeds to be constant after normalization. -/

variable {F : Frame K} {w a c r s U b V e : K}

variable {j : K}

theorem Mode.idle (m : Mode F w a c U b) (g : Phases F w a c r s) (u : F.u U=0) :
    F.l b=0 ∧ F.l (F.l U)=0 := by
  have f : F.l b=0 :=
    (mul_eq_zero.mp (m.lb.trans (by rw [u,mul_zero]))).resolve_left g.na
  have h := congrArg F.u f
  rw [F.ul,m.ub,dprod,g.wa.2.1,zero_mul,zero_add,map_zero] at h
  exact ⟨f,(mul_eq_zero.mp h).resolve_left g.na⟩

theorem no_idle (m : Mode F w a c U b) (n : Mode F w a c V e)
    (g : Phases F w a c r s) (u : F.u U=0) (v : F.u V=0)
    (nb : b≠0) (ne : e≠0) (f : b*e=j*(U*V)) (h : F.u j≠0) (t : F.l j=0) : False := by
  have i : j*(U*V)≠0 := by rw [←f];exact mul_ne_zero nb ne
  obtain ⟨nj,nuv⟩ := mul_ne_zero_iff.mp i
  obtain ⟨nu,nv⟩ := mul_ne_zero_iff.mp nuv
  obtain ⟨lb,l2⟩ := m.idle g u
  obtain ⟨le,r2⟩ := n.idle g v
  have q := congrArg F.l f
  rw [dprod,dprod,lb,le,t,zero_mul,mul_zero,zero_mul,zero_add,zero_add] at q
  have z := (mul_eq_zero.mp q.symm).resolve_left nj
  have d := congrArg F.l z
  rw [dprod,map_add,dprod,dprod,l2,r2,map_zero] at d
  have l : F.l U*F.l V=0 := by linear_combination d/2
  rw [dprod] at z
  have y : F.l U=0 := by
    rcases mul_eq_zero.mp l with a|a
    · exact a
    rw [a,mul_zero,add_zero] at z
    exact (mul_eq_zero.mp z).resolve_right nv
  rw [y,zero_mul,zero_add] at z
  have k := (mul_eq_zero.mp z).resolve_left nu
  have p := congrArg F.u f
  rw [dprod,dprod,dprod,m.ub,n.ub,y,k,u,v] at p
  exact mul_ne_zero h nuv (by linear_combination -p)

theorem speeds (m : Mode F w a c U b) (n : Mode F w a c V e)
    (g : Phases F w a c r s) (nb : b≠0) (ne : e≠0) (f : b*e=j*(U*V))
    (h : F.u j≠0) (t : F.l j=0) (y : Z F j=0) : r=0 ∧ s=0 := by
  have z : Z F (b*e)=0 := by
    rw [f,dprod,dprod,m.stationary g,n.stationary g,y]
    ring
  by_cases u : F.u U=0
  · by_cases v : F.u V=0
    · exact (no_idle m n g u v nb ne f h t).elim
    exact n.active m g v nb (by rw [mul_comm e,z])
  exact m.active n g u ne z

theorem modes (m : Mode F w a c U b) (n : Mode F w a c V e)
    (g : Phases F w a c r s) (nb : b≠0) (ne : e≠0) (f : b*e=j*(U*V))
    (h : F.u j≠0) (t : F.l j=0) (y : Z F j=0) :
    Fixed F a ∧ Fixed F c ∧ Z F U=0 ∧ Z F V=0 ∧ Z F b=0 ∧ Z F e=0 := by
  obtain ⟨p,q⟩ := speeds m n g nb ne f h t y
  have za : Z F a=0 := by rw [g.za,p,zero_mul]
  have zc : Z F c=0 := by rw [g.zc,q,zero_mul,neg_zero]
  have again {Y d : K} (i : Mode F w a c Y d) : Z F (Z F d)=0 := by
    rw [step F d,i.ub,i.vb,map_sub,dprod,dprod,za,zc,zl,zr,i.stationary g,map_zero,map_zero]
    ring
  have z : Z F (b*e)=0 := by
    rw [f,dprod,dprod,m.stationary g,n.stationary g,y]
    ring
  have l := congrArg (Z F) z
  rw [dprod,map_add,dprod,dprod,again m,again n,map_zero] at l
  have l' : Z F b*Z F e=0 := by linear_combination l/2
  rw [dprod] at z
  have u : Z F b=0 := by
    rcases mul_eq_zero.mp l' with k|k
    · exact k
    rw [k,mul_zero,add_zero] at z
    exact (mul_eq_zero.mp z).resolve_right ne
  rw [u,zero_mul,zero_add] at z
  exact ⟨⟨by rw [g.ua,p,zero_mul],g.wa.1,g.wa.2.1,g.wa.2.2⟩,
    ⟨g.wc.1,by rw [g.vc,q,zero_mul],g.wc.2.1,g.wc.2.2⟩,
    m.stationary g,n.stationary g,u,(mul_eq_zero.mp z).resolve_left nb⟩

end Cross.Axial
