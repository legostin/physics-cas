module

public import PhysicsCAS.AxialContour
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1800000
@[expose] public section
noncomputable section
namespace Cross.Axial

variable {K : Type*} [Field K] [CharZero K]

/-! The effective metric coefficient is forced by the
longitudinal balance. No sign or positivity assumption is imposed. -/

variable {F : Frame K} {w a c r s u z v y : K}

variable {H t : K}

theorem Phases.shift (g : Phases F w a c r s) (j : Fixed F H) (f : t=(H-w)/2) :
    F.u t= -w/2 ∧ Z F t=0 ∧ F.l t=0 ∧ F.r t=0 := by
  subst t
  refine ⟨?_,?_,?_,?_⟩
  · rw [F.u.leibniz_div_const _ _ (dn _ 2),smul_eq_mul,map_sub,j.u,g.uw]
    ring
  · exact ddiv _ (by rw [map_sub,g.zw,step,j.u,j.v,sub_zero,sub_zero]) (dn _ 2)
  · exact ddiv _ (by rw [map_sub,j.l,g.lw,sub_zero]) (dn _ 2)
  exact ddiv _ (by rw [map_sub,j.r,g.rw,sub_zero]) (dn _ 2)

theorem Phases.medium (g : Phases F w a c r s) (i : Fixed F a)
    (j : Fixed F H) (f : t=(H-w)/2) (n : t≠0) :
    Medium F.u (a • F.l) w (w*t⁻¹) t⁻¹ ∧ Parallel F a c t⁻¹ := by
  obtain ⟨u,v,l,y⟩ := g.shift j f
  have z := Duo.zero_inverse F.l l
  have d : F.u t⁻¹=t⁻¹*(w*t⁻¹)/2 := by
    have e := congrArg F.u (inv_mul_cancel₀ n)
    rw [dprod,u,F.u.map_one_eq_zero] at e
    linear_combination t⁻¹*e - F.u t⁻¹*(inv_mul_cancel₀ n)
  refine ⟨⟨⟨g.nw,mul_ne_zero g.nw (inv_ne_zero n),g.uw,?_,?_⟩,
      (scale_one F.ul.symm i.u).symm,?_,rfl,d,?_⟩,Duo.zero_inverse _ v,?_⟩
  · rw [dprod,g.uw,d]
    ring
  · rw [apply_scale,dprod,g.lw,z];ring
  · rw [apply_scale,g.lw,mul_zero]
  · rw [apply_scale,z,mul_zero]
  rw [z,Duo.zero_inverse F.r y,mul_zero,mul_zero]

theorem Phases.no_columns (g : Phases F w a c r s)
    (j : Fixed F H) (f : t=(H-w)/2)
    (m : Mode F w a c u z) (n : Mode F w a c v y)
    (nz : z≠0) (ny : y≠0) (rel : z*y= -t*(u*v)) (det : u*y-z*v≠0)
    (l : Reduced F w a c (inner t⁻¹ u z u z))
    (b : Reduced F w a c (inner t⁻¹ v y v y)) : False := by
  obtain ⟨x,q,h,_⟩ := g.shift j f
  have d : F.u (-t)≠0 := by
    rw [map_neg,x]
    exact neg_ne_zero.mpr (div_ne_zero (neg_ne_zero.mpr g.nw) (by norm_num))
  have nt : t≠0 := neg_ne_zero.mp (nonzero d)
  obtain ⟨i,k,_,_,p,o⟩ := modes m n g nz ny rel d
    (by rw [map_neg,h,neg_zero]) (by rw [map_neg,q,neg_zero])
  obtain ⟨G,A⟩ := g.medium i j f nt
  obtain ⟨e,r1,m1⟩ := m.parallel g p
  obtain ⟨e',r2,m2⟩ := n.parallel g o
  apply no_pair G m1 m2 det nz ny ((e.norm r1 A).reduce i k l)
    ((e'.norm r2 A).reduce i k b)
  rw [inner,rel,neg_mul,mul_neg,inv_mul_cancel_left₀ nt,add_neg_cancel]

end Cross.Axial
