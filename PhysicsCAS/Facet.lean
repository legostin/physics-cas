module

public import PhysicsCAS.Separation
public import PhysicsCAS.SupportPlane
public import PhysicsCAS.HiddenEscape

/-! Assemble finite tangent certificates and strict finite witnesses for
the global fixed-volume boundedness test with unequal coefficients. -/
@[expose] public section
noncomputable section
namespace Facet
open Real Finset Filter Topology MellinBox RadialSeries FaceCriterion AxisRemoval
set_option maxHeartbeats 2300000

variable {ι : Type*} [DecidableEq ι]

def part (t : Finset ι) (u : ℝ) (b : ι → ℝ) (M : ℕ) (i : ι) :=
  if hi : i ∈ t then SupportPlane.price (fun j : t => b j) u M ⟨i,hi⟩ else 0

def slope (s : Finset ι) (u : ℝ) (b : ι → ℝ) (M : ℕ) (i : ι) :=
  ∑ t ∈ supports s, part t u b M i

theorem extend {s t : Finset ι} (h : t ⊆ s) (u : ℝ) (b c : ι → ℝ) (M : ℕ) :
    ∑ i ∈ s, part t u b M i * exp (-u*c i) =
    ∑ i : t, SupportPlane.price (fun j : t => b j) u M i * exp (-u*c i) := by
  rw [←sum_subset h (f:=fun i => part t u b M i * exp (-u*c i))
    (fun i _ hi => by simp [part,hi])]
  rw [←sum_attach]
  apply sum_congr rfl
  intro i _
  simp [part,i.property]

theorem expression (s : Finset ι) (u : ℝ) (b c : ι → ℝ) (M : ℕ) :
    cost s u (slope s u b M) c =
    ∑ t ∈ supports s, ∑ i : t,
      SupportPlane.price (fun j : t => b j) u M i * exp (-u*c i) := by
  unfold cost slope
  simp only [sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ ht => extend (AxisRemoval.mem.mp ht).2 u b c M

theorem flat (s : Finset ι) (u : ℝ) (c : ι → ℝ) (M : ℕ) :
    Rectangular.partialSum s u c M =
      ∑ t ∈ supports s, box (fun j : t => c j) u M := by
  have f : ∀ t ∈ supports s, t.card ∈ Icc 1 s.card :=
    fun _ ht => mem_Icc.mpr ⟨card_pos.mpr (AxisRemoval.mem.mp ht).1,
      card_le_card (AxisRemoval.mem.mp ht).2⟩
  rw [←sum_fiberwise_of_maps_to f]
  refine sum_congr rfl fun k hk => ?_
  have e : {t ∈ supports s | t.card = k} = powersetCard k s := by
    ext t
    rw [mem_filter,AxisRemoval.mem,mem_powersetCard]
    exact ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨card_pos.mp (h.2.symm ▸ (mem_Icc.mp hk).1),h.1⟩,h.2⟩⟩
  rw [e]

theorem plane (s : Finset ι) {u : ℝ} (hu : 0 < u) (b c : ι → ℝ) (M : ℕ) :
    Rectangular.partialSum s u c M ≤ cost s u (slope s u b M) c := by
  rw [expression,flat]
  apply sum_le_sum
  intro t ht
  let : Nonempty t := (AxisRemoval.mem.mp ht).1.to_subtype
  exact SupportPlane.plane (fun j : t => b j) (fun j : t => c j) hu M

theorem contact (s : Finset ι) (u : ℝ) (b : ι → ℝ) (M : ℕ) :
    cost s u (slope s u b M) b = Rectangular.partialSum s u b M := by
  rw [expression,flat]
  apply sum_congr rfl
  intro t ht
  let : Nonempty t := (AxisRemoval.mem.mp ht).1.to_subtype
  exact SupportPlane.contact (fun j : t => b j) u M

/-- The same anchor b and the same vector A work on the whole face. -/
theorem majorize {s : Finset ι} {u : ℝ} (hu : s.card < 2*u) (A b : ι → ℝ)
    (h : ∀ M, ∀ i ∈ s, slope s u b M i ≤ A i) (c : ι → ℝ) :
    Rectangular.F s u c ≤ cost s u A c := by
  apply le_of_tendsto (Rectangular.converge s c hu)
  refine Eventually.of_forall fun M => ?_
  have up : 0 < u := by linarith [Nat.cast_nonneg (α:=ℝ) s.card]
  apply le_trans (plane s up b c M)
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (h M i hi) (exp_pos _).le

theorem bounded {s : Finset ι} {a : ι} (ha : a ∈ s) {u : ℝ} (hu : s.card < 2*u)
    (A b : ι → ℝ) (hA : ∀ i ∈ s, 0 ≤ A i) (top : ∀ i ∈ s, A i ≤ A a)
    (h : ∀ M, ∀ i ∈ s.erase a, slope (s.erase a) u b M i ≤ A i) :
    ∃ L, ∀ c : ι → ℝ, (∑ i ∈ s, c i = 0) → L ≤ energy s u A c := by
  rw [FaceOrder.maximum ha hu A hA top]
  exact majorize ((Nat.cast_le.mpr (card_le_card (erase_subset a s))).trans_lt hu) A b h

theorem witness {s : Finset ι} {a : ι} (ha : a ∈ s) {u : ℝ} (hu : s.card < 2*u)
    (A b : ι → ℝ) (hA : 0 ≤ A a) (M : ℕ)
    (h : cost (s.erase a) u A b < Rectangular.partialSum (s.erase a) u b M)
    (target : ℝ) : ∃ c : ι → ℝ, (∑ i ∈ s, c i = 0) ∧ energy s u A c < target := by
  have d := (Nat.cast_le.mpr (card_le_card (erase_subset a s))).trans_lt hu
  exact unstable ha hu A hA b (h.trans_le (Rectangular.lower _ _ M d)) target

end Facet
