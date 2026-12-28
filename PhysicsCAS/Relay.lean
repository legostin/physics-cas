module

public import PhysicsCAS.Holdout

/-! Transfer to another instrument with an unknown additive calibration. -/

@[expose] public section
noncomputable section
namespace RelayLaw

def Gate (y u e k z : ℝ) := |z-y| ≤ k*u+e

theorem necessary {f : ℝ → ℝ} {l r y u e k d a b : ℝ}
    (env : ∀ t ∈ Set.Icc l r, a ≤ f t ∧ f t ≤ b)
    (seen : ∃ t ∈ Set.Icc l r, Gate y u e k (d+f t)) :
    y-e-b-k*u ≤ d ∧ d ≤ y+e-a+k*u := by
  obtain ⟨t,ht,g⟩ := seen
  have h := env t ht
  have v := abs_le.mp g
  constructor <;> linarith only [h.1,h.2,v.1,v.2]

/-- The two evaluations need not be in time order or be the true extrema. -/
theorem sufficient {f : ℝ → ℝ} {l r y u e k d a b : ℝ}
    (hf : Continuous f) (hw : 0 ≤ k*u+e)
    (x : ∃ t ∈ Set.Icc l r, f t ≤ a)
    (z : ∃ t ∈ Set.Icc l r, b ≤ f t)
    (lo : y-e-b-k*u ≤ d) (hi : d ≤ y+e-a+k*u) :
    ∃ t ∈ Set.Icc l r, Gate y u e k (d+f t) := by
  obtain ⟨i,h₁,h₂⟩ := x
  obtain ⟨j,h₃,h₄⟩ := z
  obtain ⟨t,ht,h⟩ := HoldoutLaw.hit (a := y-d-k*u-e) (b := y-d+k*u+e)
    hf h₁ h₃ (by linarith) (by linarith) (by linarith)
  exact ⟨t,ht,abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩⟩

theorem every {f : ℝ → ℝ} {l r y u e k d a b : ℝ}
    (env : ∀ t ∈ Set.Icc l r, a ≤ f t ∧ f t ≤ b)
    (lo : y-e-a-k*u ≤ d) (hi : d ≤ y+e-b+k*u) :
    ∀ t ∈ Set.Icc l r, Gate y u e k (d+f t) := by
  intro t ht
  have h := env t ht
  rw [Gate,abs_le]
  constructor <;> linarith [h.1,h.2]

variable {ι : Type} [Fintype ι]

/-- Elimination of a single unknown level is exact, including the diagonal pairs. -/
theorem pairs [Nonempty ι] (x y u : ι → ℝ) (k : ℝ) :
    (∃ d, ∀ i, x i - k*u i ≤ d ∧ d ≤ y i + k*u i) ↔
    (∀ i j, x i-y j ≤ k*(u i+u j)) := by
  constructor
  · rintro ⟨d,h⟩ i j
    linarith only [(h i).1,(h j).2]
  · intro h
    obtain ⟨i,_,m⟩ := Finset.exists_max_image Finset.univ (fun j => x j-k*u j)
      Finset.univ_nonempty
    refine ⟨x i-k*u i,fun j => ⟨m j (Finset.mem_univ _),?_⟩⟩
    linarith only [h i j]

theorem inverse {L H a b c x y d : ℝ} (hc : 0 ≤ c)
    (hx : x ≤ b) (hy : a ≤ y)
    (hl : L ≤ d+c*x) (hh : d+c*y ≤ H) :
    (a-b)*c ≤ H-L := by
  linarith only [hl,hh,mul_le_mul_of_nonneg_left hx hc,mul_le_mul_of_nonneg_left hy hc]

theorem lower {r s u v e f k d x y : ℝ}
    (h : Gate r u e k (d+x)) (g : Gate s v f k (d+y)) :
    (r-s-e-f)+(y-x) ≤ k*(u+v) := by
  linarith only [(abs_le.mp h).1,(abs_le.mp g).2]

/-- A strictly ordered pair rules out improvement with any response preserving
that strict ordering, including a strictly increasing nonlinear readout. -/
theorem adverse {r s u v e f k d x y b : ℝ}
    (hw : 0 < u+v) (hb : b*(u+v) = r-s-e-f)
    (h : Gate r u e k (d+x)) (g : Gate s v f k (d+y))
    (w : x < y) : b < k := by
  apply lt_of_mul_lt_mul_right _ hw.le
  linarith only [hb,lower h g,w]

theorem cone {r s u v e f k d b : ℝ}
    {x y w c : ι → ℝ} (hw : 0 < u+v) (hb : b*(u+v) = r-s-e-f)
    (hw₁ : ∀ i, 0 ≤ w i) (hc : ∀ i, c i*(u+v) ≤ y i-x i)
    (h : Gate r u e k (d+∑ i, w i*x i)) (g : Gate s v f k (d+∑ i, w i*y i)) :
    b+(∑ i, w i*c i) ≤ k := by
  have t : (∑ i, w i*c i)*(u+v) ≤ (∑ i, w i*y i)-(∑ i, w i*x i) := by
    rw [Finset.sum_mul,←Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro i _
    linarith only [mul_le_mul_of_nonneg_left (hc i) (hw₁ i)]
  apply le_of_mul_le_mul_right _ hw
  linarith only [hb,t,lower h g]

theorem mix {r s u v e f k d b c w A B x y a z : ℝ}
    (hw : 0 < u+v) (hb : b*(u+v) = r-s-e-f)
    (ha : 0 ≤ A) (hg : 0 ≤ B)
    (hx : c*(u+v) ≤ y-x) (hy : w*(u+v) ≤ z-a)
    (h : Gate r u e k (d+(A*x+B*a))) (g : Gate s v f k (d+(A*y+B*z))) :
    b+A*c+B*w ≤ k := by
  apply le_of_mul_le_mul_right _ hw
  linarith only [hb,lower h g,mul_le_mul_of_nonneg_left hx ha,
    mul_le_mul_of_nonneg_left hy hg]

/-- The optimum and strict comparison survive deleting arbitrary rows outside
the active pair. No minimum for the competing family need be attained. -/
theorem retain {I : Type} {S T : Set I} {i j : I} {r u e : I → ℝ} {b d : ℝ}
    (sub : T ⊆ S) (hi : i ∈ T) (hj : j ∈ T)
    (hw : 0 < u i + u j) (hb : b*(u i+u j) = r i-r j-e i-e j)
    (ok : ∀ a ∈ S, Gate (r a) (u a) (e a) b d) :
    IsLeast {k : ℝ | ∃ c, ∀ a ∈ T, Gate (r a) (u a) (e a) k c} b ∧
    (∀ (z : I → ℝ) (k c : ℝ), z i < z j →
      (∀ a ∈ T, Gate (r a) (u a) (e a) k (c+z a)) → b < k) := by
  refine ⟨⟨⟨d,fun a ha => ok a (sub ha)⟩,?_⟩,?_⟩
  · rintro k ⟨c,h⟩
    apply le_of_mul_le_mul_right _ hw
    linarith only [hb,(abs_le.mp (h i hi)).1,(abs_le.mp (h j hj)).2]
  · intro z k c hz h
    exact adverse hw hb (h i hi) (h j hj) hz

end RelayLaw
