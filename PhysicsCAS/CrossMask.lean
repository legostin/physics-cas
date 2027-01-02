module

public import PhysicsCAS.Crossing
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1200000
@[expose] public section
noncomputable section
namespace Cross

variable {K : Type*} [Field K] [CharZero K]

/-! Three polynomial models with explicit upper and lower bounds.
At profile zeros only the background is visible. -/

def hidden (x y : K) : Sky K := ⟨1-x^2,0,4,0,4+y^2⟩

def Single (F : Frame K) (Q : Sky K) :=
  ∃ A s, Maxwell F A ∧ Match Q A A s

variable {F : Frame K} {i x y : K}

theorem baseline (F : Frame K) : Single F (hidden 0 0) := by
  refine ⟨⟨1,0,2⟩,1,Maxwell.constants _ _ _ (Fixed.one F) (Fixed.zero F) (Fixed.two F),?_⟩
  constructor <;> norm_num [hidden]

theorem one_side (u : RightMoving F x) (n : F.u x≠0) :
    UnitMixed F (hidden x 0) ∧ ¬Single F (hidden x 0) := by
  constructor
  · refine ⟨⟨1+x,0,2⟩,⟨1-x,0,2⟩,Maxwell.flat ?_ ?_,Maxwell.flat ?_ ?_,?_⟩
    · simp [RightMoving,u.1,u.2.1,u.2.2]
    · simp only [LeftMoving,dn,true_and]
    · simp [RightMoving,u.1,u.2.1,u.2.2]
    · simp only [LeftMoving,dn,true_and]
    constructor
    · exact one_ne_zero
    all_goals simp only [hidden]; ring
  rintro ⟨A,s,_,g⟩
  have a := g.n
  have b := g.m
  have c := g.p
  have d := g.q
  simp only [hidden,mul_zero] at a b c d
  have z : A.c≠0 := by
    intro e
    rw [e] at d
    exact g.nz (by linear_combination -d/4)
  have w : A.b=0 := by
    apply mul_right_cancel₀ z
    linear_combination a/2
  rw [w] at b
  have f : A.a=A.c/2 := by
    apply mul_right_cancel₀ z
    linear_combination (b-d)/2
  rw [f] at c
  exact mul_ne_zero g.nz (pow_ne_zero 2 (nonzero n)) (by linear_combination c-d/4)

theorem both_sides (f : Fixed F i) (j : i^2= -1)
    (u : RightMoving F x) (v : LeftMoving F y) (a : F.u x≠0) (b : F.v y≠0) :
    Travel F (hidden x y) ∧ ¬Mixed F (hidden x y) ∧ ¬Pair F (hidden x y) ∧
    Triple F (hidden x y) := by
  have g : Travel F (hidden x y) := by
    constructor
    · simp only [hidden,map_sub,Derivation.map_one_eq_zero,dsq,zero_sub,neg_ne_zero]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (nonzero a)) a
    · simp only [hidden,map_add,dn,dsq,zero_add]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (nonzero b)) b
    all_goals simp only [hidden,map_sub,map_add,dn,dsq,Derivation.map_one_eq_zero,
      u.1,u.2.1,u.2.2,v.1,v.2.1,v.2.2,mul_zero,zero_add,sub_zero]
    · exact Fixed.zero F
    · constructor <;> apply dn
    exact Fixed.zero F
  have z : ¬Pure (hidden x y) := fun k => (by norm_num : (4:K)≠0) k.2.1
  refine ⟨g,fun e => z ((recognize g).mp e).1,fun e => z ((pair_iff g f j).mp e).1,?_⟩
  refine ⟨⟨1,0,2⟩,⟨i*x,0,0⟩,⟨0,0,y⟩,
    Maxwell.constants _ _ _ (Fixed.one F) (Fixed.zero F) (Fixed.two F),
    Maxwell.flat ?_ (by simp [LeftMoving]),Maxwell.flat (by simp [RightMoving]) v,?_⟩
  · simp only [RightMoving,dprod,f.v,f.l,f.r,u.1,u.2.1,u.2.2,mul_zero,zero_mul,
      add_zero,true_and]
  apply Sky.ext <;> simp only [add,square,product,hidden]
  · linear_combination x^2*j
  all_goals ring

theorem always_free (u : RightMoving F x) (v : LeftMoving F y) :
    Planar F (hidden x y) ∧ Free F (hidden x y) := by
  constructor <;> constructor <;>
    simp only [hidden,map_add,map_sub,dsq,dn,map_zero,Derivation.map_one_eq_zero,
      u.1,u.2.1,u.2.2,v.1,v.2.1,v.2.2,mul_zero,zero_add,sub_zero]

end Cross
