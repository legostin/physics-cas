module

public import PhysicsCAS.ProbeTube

/-! From a compact normalized test to full column rank of every perturbed
evaluation matrix, with no bound on the coefficients of a proposed law. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
@[expose] public section
noncomputable section
namespace PolynomialProbe.Robust
open Set

variable {d : ℕ} {E : ℕ → ℝ} {z v : ℕ → ℂ}

theorem preserve (h : ready d E z)
    (he : ∀ i<offset d, v i = z i) : ready d E v :=
  fun p hp e a zero => h p hp e a fun i hi => by rw [←he i hi]; exact zero i hi

theorem extendRow (h : ready d E z) :
    ∃ B : ℝ, 0<B ∧ ∀ v : ℕ → ℂ, (∀ i<offset d, v i=z i) →
      (∀ j : Fin (d+1), ∃ r : ℝ, B<r ∧ v (offset d+j.val)=r • dir j) →
        ready (d+1) E v := by
  obtain ⟨δ,hδ,good⟩ := tolerance h
  refine ⟨δ⁻¹,inv_pos.mpr hδ,?_⟩
  intro v eq row p hp e he zero
  choose r radii loc using row
  have pos (j) := (inv_pos.mpr hδ).trans (radii j)
  have tiny (j) : |(r j)⁻¹|<δ := by
    rw [abs_of_pos (inv_pos.mpr (pos j))]
    simpa only [inv_inv] using (inv_lt_inv₀ (pos j) (inv_pos.mpr hδ)).mpr (radii j)
  rcases good _ tiny p hp e he with s|⟨i,hi,ne⟩|⟨j,ne⟩
  · exact s
  · apply False.elim
    apply ne
    have t := zero i (hi.trans (offset_mono (Nat.lt_succ_self d)))
    rwa [eq i hi] at t
  exfalso
  apply ne
  have lt : offset d+j.val<offset (d+1) := by rw [offset]; omega
  have t := zero _ lt
  rw [loc j] at t
  change scaled p d j (e (offset d+j.val)) (r j)⁻¹ = 0
  rw [atScale _ _ _ _ (pos j),t,mul_zero]

def rescale (D : ℕ) (p : Coeff) (M : ℝ) : Coeff :=
  fun k j => if k<D ∧ j≤k then p k j/M else 0

theorem test_rescale (d : ℕ) (p : Coeff) (M : ℝ) (z : ℂ) :
    test (rescale d p M) d z = test p d z / M := by
  unfold test
  rw [div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  unfold block
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj => ?_
  have u := Finset.mem_range.mp hk
  have w := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  rw [rescale,ite_eq_left ⟨u,w⟩]
  ring

def keys (D : ℕ) :=
  ((Finset.range D) ×ˢ (Finset.range D)).filter fun q => q.2 ≤ q.1

theorem membership (d k j : ℕ) : (k,j) ∈ keys d ↔ k<d ∧ j≤k := by
  simp only [keys,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
  omega

/-- Every possible dataset in these error balls has full rank on all
monomials of total degree strictly below d. -/
def rank (d : ℕ) (E : ℕ → ℝ) (z : ℕ → ℂ) :=
  ∀ p : Coeff, ∀ e∈disturbances E, (∀ i<offset d, test p d (z i+e i)=0) →
    ∀ k<d, ∀ j≤k, p k j=0

theorem normalized {p : Coeff}
    (h : ∀ M : ℝ, rescale d p M ∈ box → small d (rescale d p M)) :
    ∀ k<d, ∀ j≤k, p k j=0 := by
  intro k hk j hj
  by_contra ne
  let f := fun q : ℕ × ℕ => |p q.1 q.2|
  have witness := (membership d k j).mpr ⟨hk,hj⟩
  obtain ⟨⟨r,s⟩,rs,bound⟩ := Finset.exists_max_image (keys d) f ⟨_,witness⟩
  obtain ⟨hr,hs⟩ := (membership ..).mp rs
  let M := |p r s|
  have hm : 0<M := (abs_pos.mpr ne).trans_le (bound _ witness)
  have v : rescale d p M ∈ box := by
    intro a b
    unfold rescale
    split
    · rename_i t
      have u : |p a b|≤M := bound _ ((membership d a b).mpr t)
      exact abs_le.mp (by rwa [abs_div,abs_of_pos hm,div_le_one hm])
    norm_num
  have w := h M v
  have u : |rescale d p M r s|<1 := w ⟨r,hr⟩ ⟨s,Nat.lt_succ_of_le hs⟩
  rw [rescale,ite_eq_left ⟨hr,hs⟩,abs_div,abs_of_pos hm] at u
  exact lt_irrefl _ ((div_lt_one hm).mp u)

theorem fullRank (h : ready d E z) : rank d E z := by
  intro p e he zero
  refine normalized (fun M hp => h _ hp e he ?_)
  intro i hi
  rw [test_rescale,zero i hi,zero_div]

end PolynomialProbe.Robust
