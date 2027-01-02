module

public import PhysicsCAS.DuoAlignment
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace Cross.Duo

variable {K : Type*} [Field K] [CharZero K]

/-! A putative longitudinal square has to occupy the entire
middle channel by itself apart from the travelling square.
The equation of its scalar then rules it out. -/

variable {D E : Op K} {a b c d e f x y : K}

theorem Shape.isolated (s : Shape D E a b c d e f x y) (l : b≠0) : a=0 := by
  rcases s.end_zero l with z|z
  · exact z
  subst d
  exfalso
  have na : a≠0 := fun j => s.up (by simp [mv,j])
  have nd : D a≠0 := by
    intro t
    have u := s.up
    have k := s.k
    simp only [side,mv,map_add,dprod,dsq,s.fb,t,map_zero,
      zero_mul,mul_zero,add_zero] at k u
    have g : D x=0 := (mul_eq_zero.mp ((mul_eq_zero.mp k).resolve_right l)).resolve_right na
    exact u (by simp [g])
  obtain ⟨h,j⟩ := s.flip.hold (s.flip.free l)
  rcases s.flip.end_zero l with u|u
  · subst c
    have nf : f≠0 := fun t => s.down (by simp [mv,t])
    have dy := (mul_eq_zero.mp j).resolve_right nf
    have dx := (s.must l).resolve_right (not_not.mpr dy)
    have m := s.m
    simp only [mid,map_add,dprod,dn,dsq,s.fb,s.fe,dy,zero_mul,
      mul_zero,add_zero,zero_add] at m
    exact mul_ne_zero dx (mul_ne_zero (show (2:K)≠0 by norm_num) (pow_ne_zero 2 l)) m
  subst f
  have nc : c≠0 := fun t => s.down (by simp [mv,t])
  have dx := (mul_eq_zero.mp h).resolve_right nc
  have k := s.k
  simp only [side,dprod,s.fb,dx,zero_mul,mul_zero,add_zero,zero_add] at k
  exact mul_ne_zero (mul_ne_zero s.nx nd) l k

theorem isolated_absurd (s : Settings D E 0 b 0 d e f x y) (l : b≠0) : False := by
  have nd : d≠0 := fun j => s.up (by simp [mv,j])
  have nf : f≠0 := fun j => s.down (by simp [mv,j])
  have ey := (mul_eq_zero.mp (s.hold (s.free l)).2).resolve_right nd
  have dy := (mul_eq_zero.mp (s.flip.hold (s.flip.free l)).2).resolve_right nf
  have dx := (s.must l).resolve_right (not_not.mpr dy)
  have du : D d≠0 := by
    intro h
    exact s.up (by simp [mv,dy,h])
  have fv : E f≠0 := by
    intro h
    exact s.down (by simp [mv,ey,h])
  have m := s.m
  have r := s.r
  simp only [mid,map_add,dprod,dn,dsq,s.fb,s.fe,s.db,s.de,s.df,s.dd,dy,ey,zero_mul,mul_zero,add_zero,zero_add] at m r
  have j := congrArg D r
  simp only [map_add,dprod,dsq,dn,map_zero,s.fb,s.swap f,s.df,dy,zero_mul,
    mul_zero,add_zero,zero_add] at j
  have w := s.wx
  unfold invWave at w
  have u : 2*b^2*x + 2*y*d*f=0 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero s.ny du) fv)
    rw [mul_zero]
    linear_combination 2*b^2*x*j - 4*b^4*w -
      2*(2*b^2*E x)*m + 2*y*D d*f*r
  have g := congrArg D u
  simp only [map_add,map_zero,dprod,dn,dsq,s.fb,dy,s.df] at g
  apply dx
  apply mul_right_cancel₀ (mul_ne_zero (show (2:K)≠0 by norm_num) (pow_ne_zero 2 l))
  rw [zero_mul]
  linear_combination 2*m-g

theorem Settings.transverse (s : Settings D E a b c d e f x y) : b=0 := by
  by_contra l
  have i := s.isolated l
  have j := s.flip.isolated l
  subst a c
  exact isolated_absurd s l

end Cross.Duo
