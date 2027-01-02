module

public import PhysicsCAS.GainPlane
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option maxHeartbeats 2800000
@[expose] public section
noncomputable section
namespace CopyBound.Gain
open Matrix Finset Nearest Half
open scoped ComplexConjugate

/-! Work in an eigenbasis of the real part. The imaginary diagonal is
orthogonal to both the real diagonal and the constant vector. -/

def form (s r a b c : ℝ) : Tensor :=
  !![⟨1,-r*s⟩, ⟨0,c⟩, ⟨0,b⟩;
     ⟨0,c⟩, ⟨-(1+s)/2,r*(s-3)/2⟩, ⟨0,a⟩;
     ⟨0,b⟩, ⟨0,a⟩, ⟨-(1-s)/2,r*(s+3)/2⟩]

def inner (Q : Tensor) (x : Vector3) := star x ⬝ᵥ Q *ᵥ x

def result (Q : Tensor) (x : Vector3) :=
  8*size (Q *ᵥ x)+4*‖inner Q x‖^2-4*power Q-2*(I₂ Q).re

def Good (Q : Tensor) :=
  ∃ x : Vector3, size x=1 ∧ 2*power Q + ‖I₂ Q‖ ≤ 4*size (Q *ᵥ x)+2*‖inner Q x‖^2

def plane (u v w : ℝ) : Vector3 := ![0,(u:ℂ),⟨v,w⟩]

variable {s r a b c L X Y u v w : ℝ}

theorem parameters (s r a b c : ℝ) :
    power (form s r a b c) = (1+3*r^2)*(3+s^2)/2+2*(a^2+b^2+c^2) ∧
    (I₂ (form s r a b c)).re=(1-3*r^2)*(3+s^2)/2-2*(a^2+b^2+c^2) := by
  constructor
  · simp [power,form,Fin.sum_univ_succ,Complex.sq_norm,Complex.normSq_apply]
    ring
  simp [I₂,form,trace,Fin.sum_univ_succ]
  ring

theorem axis (s r a b c : ℝ) :
    result (form s r a b c) ![1,0,0]=4*(cut s r+b^2+c^2-a^2) := by
  obtain ⟨p,i⟩ := parameters s r a b c
  rw [result,p,i]
  simp [inner,cut,form,mulVec,dotProduct,size,Fin.sum_univ_succ,Complex.sq_norm,
    Complex.normSq_apply]
  ring

theorem realize (n : 0≤L) (cap : L^2+X^2+Y^2=1) :
    ∃ u v w : ℝ, u^2=(1+L)/2 ∧ v^2+w^2=(1-L)/2 ∧ 2*u*v=X ∧ 2*u*w=Y := by
  let u := Real.sqrt ((1+L)/2)
  have z : 0<u := by unfold u;positivity
  have m : u^2=(1+L)/2 := Real.sq_sqrt (by positivity)
  refine ⟨u,X/(2*u),Y/(2*u),m,?_,by field_simp,by field_simp⟩
  field_simp
  nlinarith only [cap,m,congrArg (fun t : ℝ => L*t) m]

theorem inner_plane (s r a b c : ℝ) (j : u^2=(1+L)/2) (k : v^2+w^2=(1-L)/2)
    (z : 2*u*v=X) :
    inner (form s r a b c) (plane u v w)=⟨-(1+s*L)/2,(r*(s-3*L)+2*a*X)/2⟩ := by
  apply Complex.ext <;>
    simp [inner,form,plane,mulVec,dotProduct,Fin.sum_univ_succ]
  · linear_combination -(1+s)/2*j - (1-s)/2*k
  linear_combination r*(s-3)/2*j + r*(s+3)/2*k + a*z

theorem size_plane (s r a b c : ℝ) (j : u^2=(1+L)/2) (k : v^2+w^2=(1-L)/2)
    (z : 2*u*v=X) (t : 2*u*w=Y) :
    size (form s r a b c *ᵥ plane u v w) =
      (2*b^2+2*c^2+1+r^2*s^2+s^2+9*r^2+4*a^2)/4 +
      ((1-3*r^2)*s+c^2-b^2)*L/2 + (r*s*a+b*c)*X + s*a*Y := by
  simp [size,form,plane,mulVec,dotProduct,Fin.sum_univ_succ,
    Complex.sq_norm,Complex.normSq_apply]
  linear_combination (c^2+(1+s)^2/4+(r*(s-3))^2/4+a^2)*j +
    (b^2+(1-s)^2/4+(r*(s+3))^2/4+a^2)*k + (r*s*a+b*c)*z + s*a*t


theorem plane_formula (s r a b c : ℝ)
    (j : u^2=(1+L)/2) (k : v^2+w^2=(1-L)/2) (z : 2*u*v=X) (t : 2*u*w=Y) :
    result (form s r a b c) (plane u v w) =
      merit s r L (a*X) (a*Y) + 4*(a^2-cut s r+(c^2-b^2)*L+2*b*c*X) := by
  obtain ⟨p,i⟩ := parameters s r a b c
  rw [result,p,i,inner_plane s r a b c j k z,size_plane s r a b c j k z t,
    Complex.sq_norm,Complex.normSq_apply,merit,cut]
  dsimp
  ring

theorem off_axis (b c : ℝ) (cap : L^2+X^2+Y^2=1) :
    -(b^2+c^2) ≤ (c^2-b^2)*L+2*b*c*X := by
  have g : ((c^2-b^2)*L+2*b*c*X)^2 + (2*b*c*L-(c^2-b^2)*X)^2 +
      ((b^2+c^2)*Y)^2 = (b^2+c^2)^2 := by
    linear_combination (b^2+c^2)^2*cap
  nlinarith only [g,sq_nonneg (2*b*c*L-(c^2-b^2)*X),sq_nonneg ((b^2+c^2)*Y),
    sq_nonneg b,sq_nonneg c]

theorem form_good (hs : 0≤s) (ls : s≤1)
    (phase : ‖I₂ (form s r a b c)‖=(I₂ (form s r a b c)).re) :
    Good (form s r a b c) := by
  suffices ∃ x, size x=1 ∧ 0≤result (form s r a b c) x by
    obtain ⟨x,e,v⟩ := this
    refine ⟨x,e,?_⟩
    rw [phase]
    unfold result at v
    linarith only [v]
  by_cases easy : a^2≤cut s r+b^2+c^2
  · exact ⟨![1,0,0],by simp [size,Fin.sum_univ_succ],by rw [axis];linarith⟩
  have h : 0≤1-3*r^2 := by
    have g := (norm_nonneg _).trans phase.le
    rw [(parameters s r a b c).2] at g
    apply nonneg_of_mul_nonneg_left _ (show 0<3+s^2 by positivity)
    linarith only [g,sq_nonneg a,sq_nonneg b,sq_nonneg c]
  obtain ⟨L,X,Y,n,cap,m⟩ := direction a hs ls h (by linarith [sq_nonneg b,sq_nonneg c])
  obtain ⟨u,v,w,j,k,z,t⟩ := realize n cap
  refine ⟨plane u v w,?_,?_⟩
  · simp [size,plane,Fin.sum_univ_succ,Complex.sq_norm,Complex.normSq_apply]
    linarith only [j,k]
  rw [plane_formula s r a b c j k z t]
  linarith only [m,off_axis b c cap,easy]


end CopyBound.Gain
