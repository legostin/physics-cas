module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! Exact integer image and fibres of two exhibited flux classes at
fixed p'₃ = 20/3, c₀ = -8. No topological assumption is hidden here:
the propositions below specify precisely the input set. -/
@[expose] public section
namespace FluxClass
set_option maxHeartbeats 1600000

structure Raw where
  a : ℤ
  b : ℤ
  u : ℤ
  v : ℤ
  g : ℤ
deriving DecidableEq

/-- The two representatives of Exact.md with independent eight-unit shifts. -/
def available (p : Raw) : Prop :=
  p.a % 4 = 0 ∧ p.b % 8 = p.a % 8 ∧ p.u % 8 = p.a % 8 ∧
  p.v % 8 = p.a % 8 ∧ (p.g+p.a-4) % 8 = 0

/-- x and y measure n₁ and n₂ in units of 2/3. z is the effective g. -/
def projects (p : Raw) (x y z : ℤ) : Prop :=
  6*p.a + 5*p.u = 4*x ∧ 6*p.b + 5*p.v = 4*y ∧ 8*p.g - p.u*p.v = 8*z

def image (x y z : ℤ) : Prop :=
  x % 2 = y % 2 ∧ (z-2*x*y+4) % 8 = 0

def lift (x y z i j : ℤ) : Raw :=
  ⟨4*x+40*i,4*y+40*j,-4*x-48*i,-4*y-48*j,z+2*(x+12*i)*(y+12*j)⟩

theorem parity {x y : ℤ} (h : x%2=y%2) : (x*y)%2=x%2 := by
  rw [Int.mul_emod,h]
  rcases (show y%2=0 ∨ y%2=1 by omega) with t|t <;> rw [t] <;> decide

theorem usable (x y z i j : ℤ) : available (lift x y z i j) ↔ image x y z := by
  unfold available image lift
  dsimp
  have g : 2*(x+12*i)*(y+12*j) = 2*(x*y) + 8*(3*i*y+3*x*j+36*i*j) := by ring
  rw [g,show 2*x*y = 2*(x*y) by ring]
  constructor
  · intro h
    have e : x%2=y%2 := by omega
    have := parity e
    omega
  · rintro ⟨e,b⟩
    have := parity e
    omega

theorem realizes (x y z i j : ℤ) : projects (lift x y z i j) x y z := by
  unfold projects lift
  dsimp
  exact ⟨by ring,by ring,by ring⟩

theorem inverse {p : Raw} {x y z : ℤ} (e : available p) (r : projects p x y z) :
    ∃ i j, p = lift x y z i j := by
  rcases p with ⟨a,b,u,v,g⟩
  unfold available at e
  unfold projects at r
  dsimp at e r
  let i := (a-4*x)/40
  let j := (b-4*y)/40
  have a1 : a=4*x+40*i := by unfold i; omega
  have b1 : b=4*y+40*j := by unfold j; omega
  have u1 : u= -4*x-48*i := by omega
  have v1 : v= -4*y-48*j := by omega
  have g1 : g = z+2*(x+12*i)*(y+12*j) := by
    have h := r.2.2
    rw [u1,v1] at h
    apply mul_left_cancel₀ (by decide : (8:ℤ) ≠ 0)
    linear_combination h
  exact ⟨i,j,by unfold lift; congr 1⟩

theorem full (p : Raw) (x y z : ℤ) :
    available p ∧ projects p x y z ↔
    image x y z ∧ ∃ i j, p = lift x y z i j := by
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨i,j,h⟩ := inverse a b
    rw [h] at a
    exact ⟨(usable x y z i j).mp a,i,j,h⟩
  · rintro ⟨h,i,j,rfl⟩
    exact ⟨(usable x y z i j).mpr h,realizes _ _ _ _ _⟩

theorem onto (x y z : ℤ) :
    (∃ p, available p ∧ projects p x y z) ↔ image x y z := by
  constructor
  · rintro ⟨p,e⟩
    exact ((full p x y z).mp e).1
  · intro h
    exact ⟨lift x y z 0 0,(usable _ _ _ _ _).mpr h,realizes _ _ _ _ _⟩

theorem unique {p : Raw} {x y z i j k l : ℤ}
    (a : p = lift x y z i j) (b : p = lift x y z k l) : i=k ∧ j=l := by
  have c := congrArg Raw.a (a.symm.trans b)
  have d := congrArg Raw.b (a.symm.trans b)
  simp only [lift] at c d
  omega

theorem determines {p : Raw} {x y z r s t : ℤ} (a : projects p x y z) (b : projects p r s t) :
    x=r ∧ y=s ∧ z=t := by
  unfold projects at *
  omega

theorem defined {p : Raw} (a : available p) : ∃ x y z, projects p x y z := by
  unfold available at a
  have hu : p.u = 4*(p.u/4) := by omega
  have hv : p.v = 4*(p.v/4) := by omega
  refine ⟨(6*p.a+5*p.u)/4,(6*p.b+5*p.v)/4,p.g-2*(p.u/4)*(p.v/4),by omega,by omega,?_⟩
  conv_lhs =>
    rw [hu,hv]
  ring

theorem small {x y z : ℤ} (h : image x y z) (a : -1 ≤ x) (b : x ≤ 1)
    (c : -1 ≤ y) (d : y ≤ 1) :
    (x=0 ∧ y=0 ∧ z%8=4) ∨
    ((x=1 ∧ y=1 ∨ x= -1 ∧ y= -1) ∧ z%8=6) ∨
    ((x=1 ∧ y= -1 ∨ x= -1 ∧ y=1) ∧ z%8=2) := by
  unfold image at h
  rcases (show x= -1 ∨ x=0 ∨ x=1 by omega) with rfl|rfl|rfl <;>
    rcases (show y= -1 ∨ y=0 ∨ y=1 by omega) with rfl|rfl|rfl <;> omega

theorem spacing (z : ℤ) :
    (∃ p x, available p ∧ projects p x 1 z ∧ -1 ≤ x ∧ x ≤ 1) ↔ z%4=2 := by
  constructor
  · rintro ⟨p,x,a,b,c,d⟩
    have := small ((full _ _ _ _).mp ⟨a,b⟩).1 c d (by decide) (by decide)
    omega
  · intro h
    rcases (show z%8=6 ∨ z%8=2 by omega) with e|e
    · obtain ⟨p,a,b⟩ := (onto 1 1 z).mpr (by unfold image; omega)
      exact ⟨p,1,a,b,by decide,by decide⟩
    · obtain ⟨p,a,b⟩ := (onto (-1) 1 z).mpr (by unfold image; omega)
      exact ⟨p,-1,a,b,by decide,by decide⟩

end FluxClass
