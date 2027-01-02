module

public import PhysicsCAS.CrossTensor
public import PhysicsCAS.CrossFree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1200000
@[expose] public section
noncomputable section
namespace Cross

variable {K : Type*} [Field K] [CharZero K]

/-! Each column of the symmetric trace-free tensor obeys the vacuum
divergence and curl equations exactly when the spin-two equations hold. -/

def low (Q : Sky K) : Ray K := ⟨Q.p,Q.k/2,Q.m/6⟩
def high (Q : Sky K) : Ray K := ⟨Q.m/6,Q.n/2,Q.q⟩
def mid (Q : Sky K) : Ray K := ⟨Q.k,Q.m/3,Q.n⟩

def Columns (F : Frame K) (i : K) (T : Vec (Vec K)) :=
  EM F i T.x ∧ EM F i T.y ∧ EM F i T.z

variable {F : Frame K} {i : K} {Q : Sky K}

theorem dfrac (D : Op K) (x : K) (n : ℕ) [n.AtLeastTwo] :
    D (x / ofNat(n))=D x / ofNat(n) := by
  rw [D.leibniz_div_const _ _ (dn D n),smul_eq_mul,div_eq_mul_inv,mul_comm]

theorem free_iff : Free F Q ↔ Maxwell F (low Q) ∧ Maxwell F (high Q) := by
  constructor
  · rintro ⟨a,b,c,d,e,f,g,h⟩
    constructor <;> constructor <;> simp only [low,high,dfrac]
    · linear_combination a/2
    · linear_combination b/6
    · linear_combination g/6
    · linear_combination h/2
    · linear_combination c/6
    · linear_combination d/2
    · linear_combination e/2
    linear_combination f/6
  rintro ⟨⟨a,b,c,d⟩,⟨e,f,g,h⟩⟩
  simp only [low,high,dfrac] at a b c d e f g h
  exact ⟨by linear_combination 2*a,by linear_combination 6*b,by linear_combination 6*e,
    by linear_combination 2*f,by linear_combination 2*g,by linear_combination 6*h,
    by linear_combination 6*c,by linear_combination 2*d⟩

theorem Free.midpoint (t : Free F Q) : Maxwell F (mid Q) := by
  constructor <;> simp only [mid,dfrac]
  · linear_combination t.um/3
  · linear_combination t.un/3
  · linear_combination t.vm/3
  linear_combination t.vk/3

theorem halves (A B : Ray K) (j : i^2= -1) :
    combine (1/2) (-i/2) (combine 1 1 A B) (combine i (-i) A B) = A ∧
    combine (1/2) (i/2) (combine 1 1 A B) (combine i (-i) A B) = B := by
  cases A with
  | mk a b c =>
    cases B with
    | mk x y z =>
      simp only [combine,Ray.mk.injEq]
      exact ⟨⟨by linear_combination -(a-x)*j/2,by linear_combination -(b-y)*j/2,
        by linear_combination -(c-z)*j/2⟩,by linear_combination (a-x)*j/2,
        by linear_combination (b-y)*j/2,by linear_combination (c-z)*j/2⟩

theorem column_rules (Q : Sky K) (j : i^2= -1) :
    (tensor i Q).x=vector i (combine 1 1 (low Q) (high Q)) ∧
    (tensor i Q).y=vector i (combine i (-i) (low Q) (high Q)) ∧
    (tensor i Q).z=vector i (combine (-i) 0 (mid Q) (mid Q)) := by
  refine ⟨?_,?_,?_⟩ <;> apply vec_ext <;> simp only [tensor,vector,low,high,mid,combine]
  · ring
  · ring
  · ring
  · ring
  · linear_combination -(Q.p+Q.q-Q.m/3)*j
  · linear_combination (Q.k-Q.n)*j
  · ring
  · linear_combination (Q.k-Q.n)*j
  linear_combination -2*Q.m*j/3

theorem columns_iff (f : Fixed F i) (j : i^2= -1) (Q : Sky K) :
    Columns F i (tensor i Q) ↔ Free F Q := by
  obtain ⟨x,y,z⟩ := column_rules Q j
  simp only [Columns,x,y,z,em_iff f j]
  have o := Fixed.one F
  constructor
  · rintro ⟨a,b,_⟩
    apply free_iff.mpr
    have t := Fixed.two F
    have r := a.combine b (o.div t) (f.neg.div t)
    have s := a.combine b (o.div t) (f.div t)
    obtain ⟨g,k⟩ := halves (low Q) (high Q) j
    rw [g] at r
    rw [k] at s
    exact ⟨r,s⟩
  intro a
  obtain ⟨p,q⟩ := free_iff.mp a
  exact ⟨p.combine q o o,p.combine q f f.neg,
    a.midpoint.combine a.midpoint f.neg (Fixed.zero F)⟩

end Cross
