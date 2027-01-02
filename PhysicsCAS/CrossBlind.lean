module

public import PhysicsCAS.CrossPolynomial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1200000
@[expose] public section
noncomputable section
namespace Cross

variable {K : Type*} [Field K] [CharZero K]

/-! No finite schedule of finite-order point probes decides the
required number of Maxwell squares on unrestricted polynomial profiles.
The polynomials built here have real coefficients for real schedules.
No field extension is needed for their square witnesses. -/

open Polynomial

variable {F : Frame K} {i u v : K}
variable {L : Type*} [Field L] [CharZero L] [DecidableEq L]

def Invisible (s : Finset L) (N : ℕ) (p : L[X]) :=
  ∀ a∈s, ∀ j≤N, (derivative^[j] (p^2)).eval a=0

def Ranks (F : Frame K) (x y : K) :=
  (Planar F (hidden 0 0) ∧ Free F (hidden 0 0) ∧ Single F (hidden 0 0)) ∧
  (Planar F (hidden x 0) ∧ Free F (hidden x 0) ∧
    ¬Single F (hidden x 0) ∧ UnitPair F (hidden x 0)) ∧
  (Planar F (hidden x y) ∧ Free F (hidden x y) ∧
    ¬Single F (hidden x y) ∧ ¬Pair F (hidden x y) ∧ Triple F (hidden x y))

theorem ranks (f : Fixed F i) (j : i^2= -1)
    {x y : K} (p : RightMoving F x) (q : LeftMoving F y)
    (a : F.u x≠0) (b : F.v y≠0) : Ranks F x y := by
  have z : LeftMoving F 0 := by simp [LeftMoving]
  have r := always_free (by simp [RightMoving] : RightMoving F 0) z
  have t := always_free p z
  have w := always_free p q
  obtain ⟨m,n⟩ := one_side p a
  obtain ⟨l,_,g,h⟩ := both_sides f j p q a b
  refine ⟨⟨r.1,r.2,baseline F⟩,⟨t.1,t.2,n,m.pair f j⟩,w.1,w.2,?_,g,h⟩
  rintro ⟨A,s,e,d⟩
  exact no_single l e d

theorem blind (F : Frame K) (i : K) (f : Fixed F i) (j : i^2= -1)
    (u v : K) (p : RightMoving F u) (q : LeftMoving F v)
    (a : F.u u ≠ 0) (b : F.v v ≠ 0)
    (ι : L →+* K) (e : ∀ z, Fixed F (ι z)) (s t : Finset L) (N : ℕ) :
    Invisible s N (mask s N) ∧ Invisible t N (mask t N) ∧
    Ranks F ((mask s N).eval₂ ι u) ((mask t N).eval₂ ι v) := by
  refine ⟨dark s N,dark t N,ranks f j ?_ ?_
    (vary (fun x => (e x).u) a (mask_degree s N))
    (vary (fun x => (e x).v) b (mask_degree t N))⟩
  · exact ⟨silent (fun x => (e x).v) p.1 _,silent (fun x => (e x).l) p.2.1 _,
      silent (fun x => (e x).r) p.2.2 _⟩
  exact ⟨silent (fun x => (e x).u) q.1 _,silent (fun x => (e x).l) q.2.1 _,
    silent (fun x => (e x).r) q.2.2 _⟩

end Cross
