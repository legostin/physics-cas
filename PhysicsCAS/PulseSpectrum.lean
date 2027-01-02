module

public import PhysicsCAS.PulseResult
public import Mathlib.Algebra.Polynomial.Roots

/-! Classify scalar returns of a repeated unit-determinant transfer.
The recurrence is exact and independent of the physical realization. -/
@[expose] public section
noncomputable section
namespace Pulse
open Polynomial Set
set_option maxHeartbeats 2000000

def diagonal (s : ℝ) : Mat := ⟨s,0,0,s⟩

def iterate (M : Mat) : ℕ → Mat
  | 0 => diagonal 1
  | n+1 => M.mul (iterate M n)

def coeff (t : ℝ) : ℕ → State
  | 0 => (0,1)
  | n+1 =>
    let v := coeff t n
    (t*v.1+v.2,-v.1)

def pencil (M : Mat) (v : State) : Mat :=
  ⟨v.1*M.a+v.2,v.1*M.b,v.1*M.c,v.1*M.d+v.2⟩

variable {M : Mat}

theorem reduceStep (d : M.det=1) (v : State) :
    M.mul (pencil M v)=pencil M (M.tr*v.1+v.2,-v.1) := by
  unfold Mat.det at d
  apply Mat.ext <;> simp only [Mat.mul,pencil,Mat.tr]
  · linear_combination -v.1*d
  · ring
  · ring
  · linear_combination -v.1*d

theorem powerFormula (d : M.det=1) (n : ℕ) :
    iterate M n=pencil M (coeff M.tr n) := by
  induction n with
  | zero => simp [iterate,pencil,coeff,diagonal]
  | succ n ih => rw [iterate,ih,reduceStep d,coeff]

def Acts (M : Mat) (n : ℕ) (s : ℝ) : Prop :=
  ∀ v : State, (iterate M n).run v=(s*v.1,s*v.2)

theorem scalarTest (d : M.det=1) (l : -2<M.tr) (r : M.tr<2) (n : ℕ) (s : ℝ) :
    Acts M n s ↔ (coeff M.tr n).1=0 ∧ (coeff M.tr n).2=s := by
  unfold Acts
  rw [powerFormula d]
  generalize coeff M.tr n=v
  constructor
  · intro f
    have a := f (1,0)
    have b := f (0,1)
    simp [Mat.run,pencil] at a b
    have e : v.1=0 := by
      by_contra h
      have x : M.c=0 := a.2.resolve_left h
      have y : M.b=0 := b.1.resolve_left h
      have z : M.a=M.d := mul_left_cancel₀ h (add_right_cancel (a.1.trans b.2.symm))
      unfold Mat.det at d
      unfold Mat.tr at l r
      rw [x,y,z] at d
      rw [z] at l r
      nlinarith
    exact ⟨e,by simpa [e] using a.1⟩
  · rintro ⟨h,k⟩ v'
    simp [pencil,Mat.run,h,k]

theorem runPair {h : ℝ → ℝ} (b : Bump h) {c : ℝ} (l : -2<c) (r : c<2)
    (q : ℝ) : ∃ z A B, Pair h q z c A B ∧
      ∀ (n : ℕ) (s : ℝ), (Acts (B.mul A) n s ∧ Acts (A.mul B) n s) ↔
        (coeff c n).1=0 ∧ (coeff c n).2=s := by
  obtain ⟨z,A,B,m⟩ := tune b q l.le r
  have a := (paired (b.piece _) (b.piece _) m.one m.two).det
  have d := (paired (b.piece _) (b.piece _) m.two m.one).det
  have x : (A.mul B).tr=c := (Mat.cyclic _ _).trans m.value
  refine ⟨z,A,B,m,fun n s => ?_⟩
  rw [scalarTest a (by rwa [m.value]) (by rwa [m.value]),
      scalarTest d (by rwa [x]) (by rwa [x]),x,m.value,and_self]

theorem complete {f : ℝ → ℝ} {p : ℝ[X]} {Z : Finset ℝ}
    (link : ∀ x, p.eval x=f x) (ne : f 2 ≠ 0)
    (size : p.natDegree≤Z.card) (roots : ∀ x ∈ Z, f x=0) (x : ℝ) :
    f x=0 ↔ x ∈ Z := by
  classical
  have h : p≠0 := fun eq => ne (by rw [←link,eq,eval_zero])
  have sub : Z ⊆ p.roots.toFinset := by
    intro z hz
    rw [Multiset.mem_toFinset,Polynomial.mem_roots h,Polynomial.IsRoot,link]
    exact roots _ hz
  have eq := Finset.eq_of_subset_of_card_le sub
    ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans size))
  rw [eq,Multiset.mem_toFinset,Polynomial.mem_roots h,Polynomial.IsRoot,link]

theorem bracket {f : ℝ → ℝ} {a b : ℝ}
    (ct : Continuous f) (lt : a<b) (sign : f a * f b < 0) :
    ∃ z ∈ Ioo a b, f z=0 := by
  have ne : f a ≠ 0 := fun e => by rw [e,zero_mul] at sign; exact (lt_irrefl _) sign
  have nd : f b ≠ 0 := fun e => by rw [e,mul_zero] at sign; exact (lt_irrefl _) sign
  have u : ∃ z ∈ Icc a b, f z=0 := by
    rcases mul_neg_iff.mp sign with h|h
    · exact intermediate_value_Icc' lt.le ct.continuousOn ⟨h.2.le,h.1.le⟩
    · exact intermediate_value_Icc lt.le ct.continuousOn ⟨h.1.le,h.2.le⟩
  obtain ⟨z,h,e⟩ := u
  exact ⟨z,⟨lt_of_le_of_ne h.1 (by rintro rfl; contradiction),
    lt_of_le_of_ne h.2 (by rintro rfl; contradiction)⟩,e⟩

end Pulse
