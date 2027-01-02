module

public import PhysicsCAS.SeparateBasis
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1200000
@[expose] public section
noncomputable section
namespace Cross.Separate

variable {K : Type*} [Field K] [CharZero K]

/-! Derivative conversion. U and V are the nonzero chosen
scales for the profile derivatives. For a rational profile they
are usually the squares of the original denominators. -/

structure Normal (D E : Op K) (p q : K) : Prop where
  dp : D p=1
  ep : E p=0
  dq : D q=0
  eq : E q=1

structure Gradient (D E : Op K) (z t f a b : K) : Prop where
  dz : D f=a*D z+b*D t
  dt : E f=a*E z+b*E t

structure Motion (D E : Op K) (z t p U a b : K) : Prop where
  nz : U≠0
  dp : U*D p=a*D z+b*D t
  ep : U*E p=a*E z+b*E t

structure Chart (D E : Op K) (z t U V a b c d : K) : Prop where
  u : U≠0
  v : V≠0
  jac : a*d-b*c≠0
  independent : D z*E t-D t*E z≠0
  dz : (a*d-b*c)*D z=U*d
  dt : (a*d-b*c)*D t= -(U*c)
  ez : (a*d-b*c)*E z= -(V*b)
  et : (a*d-b*c)*E t=V*a

variable {D E : Op K} {p q z t U V a b c d N L i j k l s : K}

theorem normalize (dp : D p≠0) (ep : E p=0) (dq : D q=0) (eq : E q≠0) :
    Normal ((D p)⁻¹ • D) ((E q)⁻¹ • E) p q := by
  constructor <;> simp [dp,ep,dq,eq]

theorem quotient_rule (D : Op K) (m : L≠0)
    (u : D N=i*D z+j*D t) (v : D L=k*D z+l*D t) :
    L^2*D (N/L)=(i*L-N*k)*D z+(j*L-N*l)*D t := by
  rw [Derivation.leibniz_div]
  simp only [smul_eq_mul,u,v]
  field_simp
  ring

theorem Gradient.div (u : Gradient D E z t N i j) (v : Gradient D E z t L k l)
    (m : L≠0) {A B : K} (x : i*L-N*k=A) (y : j*L-N*l=B) :
    Motion D E z t (N/L) (L^2) A B := by
  rw [←x,←y]
  exact ⟨pow_ne_zero 2 m,quotient_rule D m u.dz v.dz,quotient_rule E m u.dt v.dt⟩

theorem Normal.chart (n : Normal D E p q) (x : Motion D E z t p U a b)
    (y : Motion D E z t q V c d) : Chart D E z t U V a b c d := by
  obtain ⟨u,g,h⟩ := x
  obtain ⟨v,i,j⟩ := y
  rw [n.dp,mul_one] at g
  rw [n.ep,mul_zero] at h
  rw [n.dq,mul_zero] at i
  rw [n.eq,mul_one] at j
  have f : (a*d-b*c)*(D z*E t-D t*E z)=U*V := by
    linear_combination -V*g-(a*D z+b*D t)*j+(c*D z+d*D t)*h
  obtain ⟨m,r⟩ := mul_ne_zero_iff.mp (f.symm ▸ mul_ne_zero u v :
    (a*d-b*c)*(D z*E t-D t*E z)≠0)
  refine ⟨u,v,m,r,?_,?_,?_,?_⟩
  · linear_combination -d*g+b*i
  · linear_combination c*g-a*i
  · linear_combination -d*h+b*j
  linear_combination c*h-a*j

end Cross.Separate
