module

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

/-! Match the three constant coefficients by a constant square when
the associated quadratic has a nonzero root. -/

def HasRoots (K : Type*) [Field K] := ∀ x : K, ∃ y : K, y^2=x

variable {F : Frame K} {Q : Sky K} {u v p : K}

theorem Fixed.add (x : Fixed F u) (y : Fixed F v) : Fixed F (u+v) := by
  constructor <;> simp only [map_add,x.u,x.v,x.l,x.r,y.u,y.v,y.l,y.r,add_zero]

theorem Fixed.sub (x : Fixed F u) (y : Fixed F v) : Fixed F (u-v) := by
  rw [sub_eq_add_neg]
  exact x.add y.neg

theorem Fixed.mul (x : Fixed F u) (y : Fixed F v) : Fixed F (u*v) := by
  constructor <;> simp only [dprod,x.u,x.v,x.l,x.r,y.u,y.v,y.l,y.r,mul_zero,zero_mul,add_zero]

theorem Fixed.sq (x : Fixed F u) : Fixed F (u^2) := by
  rw [_root_.sq]
  exact x.mul x

theorem root_lock (D : Op K) (g : u^2=p) (d : D p=0) : D u=0 := by
  by_cases n : u=0
  · rw [n,map_zero]
  rw [←g,dsq] at d
  exact (mul_eq_zero.mp d).resolve_left (mul_ne_zero (by norm_num) n)

theorem Fixed.root (x : Fixed F u) (h : HasRoots K) : ∃ r, Fixed F r ∧ r^2=u := by
  obtain ⟨r,g⟩ := h u
  exact ⟨r,⟨root_lock _ g x.u,root_lock _ g x.v,root_lock _ g x.l,root_lock _ g x.r⟩,g⟩

theorem Fixed.imaginary (F : Frame K) (h : HasRoots K) : ∃ i, Fixed F i ∧ i^2= -1 :=
  (Fixed.one F).neg.root h

theorem Fixed.eight (F : Frame K) : Fixed F 8 := by
  constructor <;> apply dn

theorem root_choice (f : Travel F Q) (h : HasRoots K)
    (n : ¬ (Q.m=0 ∧ Q.k*Q.n=0)) :
    ∃ t, Fixed F t ∧ t≠0 ∧ t^2-Q.m*t+2*Q.k*Q.n=0 := by
  obtain ⟨s,g,r⟩ := (f.m.sq.sub (((Fixed.eight F).mul f.k).mul f.n)).root h
  by_cases j : (Q.m+s)/2=0
  · refine ⟨(Q.m-s)/2,(f.m.sub g).div (Fixed.two F),?_,by linear_combination r/4⟩
    intro e
    apply n
    have m : Q.m=0 := by linear_combination j+e
    have a : s=0 := by linear_combination j-e
    rw [m,a] at r
    exact ⟨m,by linear_combination r/8⟩
  exact ⟨(Q.m+s)/2,(f.m.add g).div (Fixed.two F),j,by linear_combination r/4⟩

theorem middle (f : Travel F Q) (h : HasRoots K)
    (n : ¬ (Q.m=0 ∧ Q.k*Q.n=0)) :
    ∃ a b c, Fixed F a ∧ Fixed F b ∧ Fixed F c ∧
      2*a*b=Q.k ∧ 2*b*c=Q.n ∧ 2*a*c+4*b^2=Q.m := by
  obtain ⟨t,g,j,p⟩ := root_choice f h n
  obtain ⟨d,x,r⟩ := g.root h
  have e : d≠0 := fun z => j (by rw [←r,z]; ring)
  refine ⟨Q.k/d,d/2,Q.n/d,f.k.div x,x.div (Fixed.two F),f.n.div x,
    by field_simp,by field_simp,?_⟩
  field_simp
  rw [←r] at p
  linear_combination 4*p

end Cross
