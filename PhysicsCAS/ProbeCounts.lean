module

public import PhysicsCAS.ProbeArcs

/-! Counting necessary observations. The rank obstruction applies with
zero errors. The angular obstruction applies already to homogeneous laws. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace PolynomialProbe.Robust.Relative
open Set Real

variable {d : ℕ} {s : Finset ℝ} {f : ℝ → ℂ} {ρ : ℝ}

theorem lowerRank (pos : 0≤ρ) (h : resolves d ρ f s) : offset (d+1) ≤ s.card := by
  let e := (Fintype.equivFin ↥s).symm
  have v : offset (d+1) ≤ Fintype.card ↥s := by
    apply necessary (fun i => f (e i))
    intro p z k hk j hj
    apply h p f _ _ k (Nat.le_of_lt_succ hk) j hj
    · intro t _
      rw [sub_self,norm_zero]
      exact mul_nonneg pos (norm_nonneg _)
    intro t ht
    obtain ⟨i,u⟩ := e.surjective (⟨t,ht⟩ : ↥s)
    have y := z i
    simp only [u] at y
    exact y
  simpa using v

def isolate (p : Coeff) (d : ℕ) : Coeff := fun k j => if k=d then p d j else 0

theorem onlyBlock (p : Coeff) (d : ℕ) (x : ℂ) :
    test (isolate p d) (d+1) x=block p d x := by
  have low : test (isolate p d) d x=0 := Finset.sum_eq_zero fun k hk =>
    zeroBlock (fun _ _ => ite_eq_right (Finset.mem_range.mp hk).ne) x
  simp only [test_succ,low,zero_add,block,isolate,ite_true]

theorem highest (h : resolves d ρ f s) : stableForm d ρ (fun t : ↥s => f t) := by
  intro p y noise zero j hj
  let z := fun t => if a : t∈s then y ⟨t,a⟩ else f t
  have value (t) (a : t∈s) : z t=y ⟨t,a⟩ := dite_eq_left a
  have a : ∀ t∈s, ‖z t-f t‖≤ρ*‖f t‖ := by
    intro t ht
    rw [value t ht]
    exact noise ⟨t,ht⟩
  have b : ∀ t∈s, test (isolate p d) (d+1) (z t)=0 := by
    intro t ht
    rw [onlyBlock,value t ht]
    exact zero ⟨t,ht⟩
  simpa only [isolate,ite_true] using h _ _ a b d le_rfl j hj

theorem lower (hd : 0<d) (pos : 0≤ρ) (h : resolves d ρ f s) :
    ρ<threshold d ∧ offset (d+1)≤s.card ∧
      ∃ q : ℕ, 0<q ∧ d*q+1≤s.card ∧ 2*arcsin ρ<q*sector (d*q+1) := by
  have small := lt_of_not_ge (fun v => impossible hd v f s h)
  have r := lowerRank pos h
  have sPos := lt_of_lt_of_le (Nat.succ_pos d) ((offset_large _).trans r)
  obtain ⟨i,hi⟩ := Finset.card_pos.mp sPos
  have : Nonempty ↥s := ⟨⟨i,hi⟩⟩
  have one : ρ≤1 := small.le.trans (sin_le_one _)
  exact ⟨small,r,by simpa using lowerForm pos one (highest h)⟩

theorem homogeneous (hd : 0<d) (pos : 0≤ρ) (small : ρ<threshold d) (N : ℕ) :
    (∃ n : ℕ, 0<n ∧ n≤N ∧ ∃ z : Fin n → ℂ, stableForm d ρ z) ↔
      ∃ q : ℕ, 0<q ∧ d*q+1≤N ∧ 2*arcsin ρ<q*sector (d*q+1) := by
  constructor
  · rintro ⟨n,hn,u,z,h⟩
    have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    obtain ⟨q,hq,l,a⟩ := lowerForm pos (small.le.trans (sin_le_one _)) h
    rw [Fintype.card_fin] at l
    exact ⟨q,hq,l.trans u,a⟩
  rintro ⟨q,_,b,grid⟩
  exact ⟨_,Nat.succ_pos _,b,_,upperForm hd pos small q grid⟩

end PolynomialProbe.Robust.Relative
