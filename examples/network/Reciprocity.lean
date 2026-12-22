import PhysicsCAS

namespace Network
open Finset
variable {I J K : Type}

/-- Take a zero-sum combination of sources before contracting the field indices. -/
theorem weighted (sources : Finset K) (channels : Finset I)
    (w : K → ℝ) (Q : K → I → ℝ) (d : I → ℝ) (g : ℝ)
    (hw : ∑ s ∈ sources, w s = 0) :
    (∑ s ∈ sources, w s * (g + ∑ i ∈ channels, Q s i * d i)) =
      ∑ i ∈ channels, (∑ s ∈ sources, w s * Q s i) * d i := by
  simp_rw [mul_add, sum_add_distrib, ← sum_mul, hw, zero_mul, zero_add]
  simp_rw [mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

noncomputable def proj (channels : Finset I) (d : J → I → ℝ) (h : I → ℝ) (j : J) :=
  ∑ i ∈ channels, h i * d j i

noncomputable def response (fields : Finset J) (d : J → I → ℝ) (b : J → ℝ) (i : I) :=
  ∑ j ∈ fields, d j i * b j

theorem contract (c : Finset I) (f : Finset J) (d : J → I → ℝ) (h : I → ℝ) (b : J → ℝ) :
    (∑ i ∈ c, h i * response f d b i) = ∑ j ∈ f, proj c d h j * b j := by
  unfold response proj
  simp_rw [mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

theorem reciprocity (c : Finset I) (f : Finset J) (d : J → I → ℝ) (h k : I → ℝ) :
    (∑ i ∈ c, h i * response f d (proj c d k) i) =
    (∑ i ∈ c, k i * response f d (proj c d h) i) := by
  rw [contract, contract]
  exact sum_congr rfl fun j _ => mul_comm _ _

/-- A vanishing Gram test forces both the response difference and
    the projection at every anchor to vanish. -/
theorem split (c : Finset I) (f : Finset J) (d : J → I → ℝ) (h : I → ℝ) :
    0 < (∑ i ∈ c, h i * response f d (proj c d h) i) ∨
    ((∀ i, response f d (proj c d h) i = 0) ∧
     ∀ b, (∑ i ∈ c, h i * response f d b i) = 0) := by
  rw [contract]
  have hn : ∀ j ∈ f, 0 ≤ proj c d h j * proj c d h j := fun _ _ => mul_self_nonneg _
  rcases (sum_nonneg hn).eq_or_lt with hz | hp
  · right
    have h0 : ∀ j ∈ f, proj c d h j = 0 := by
      intro j hj
      exact mul_self_eq_zero.mp ((sum_eq_zero_iff_of_nonneg hn).mp hz.symm j hj)
    constructor
    · intro i
      exact sum_eq_zero fun j hj => by rw [h0 j hj, mul_zero]
    · intro b
      rw [contract]
      exact sum_eq_zero fun j hj => by rw [h0 j hj, zero_mul]
  · exact Or.inl hp

/-- Direction (-2,1,1) of the synthetic counterexample has negative energy. -/
theorem excluded (c : Finset I) (f : Finset J) (d : J → I → ℝ) (h : I → ℝ)
    (measured : (∑ i ∈ c, h i * response f d (proj c d h) i) = -2) : False := by
  rw [contract] at measured
  have hn := sum_nonneg (s := f) (fun j _ => mul_self_nonneg (proj c d h j))
  linarith

/-- The inferred combination of Be-Al and Ti-Pt readings. The two laws
    are the field strength differences for Sun-Earth and Moon-Earth. -/
theorem lunar (f : Finset J) (x y sun moon : J → ℝ)
    (hs : ∀ j ∈ f, sun j = -89/2500*x j - 333/250000*y j)
    (hm : ∀ j ∈ f, moon j = -7/10000*x j - 9/50000*y j) :
    158111/16233 * (∑ j ∈ f, (-513/100*x j - 493/500*y j) * moon j) -
    706711/162330 * (∑ j ∈ f, (-33/10*x j - 19/10*y j) * moon j) =
    ∑ j ∈ f, (-7/10*x j - 9/50*y j) * sun j := by
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro j hj
  rw [hs j hj, hm j hj]
  ring

/-- Deterministic bounds on the transferred combination. The disjunction
    is the two-source instance of split, weakened in the flat case. -/
theorem bounds (x y u v : ℝ)
    (ti : -91/10 ≤ -33/10*x - 19/10*y ∧ -33/10*x - 19/10*y ≤ 61/10)
    (be : -330 ≤ -178/25*x - 773/500*y ∧ -178/25*x - 773/500*y ≤ 390)
    (solar : -513/100*u - 493/500*v ≤ 210)
    (llr : 7/10*u + 9/50*v ≤ 180)
    (law : 0 < -89/2500*(u-x) - 333/250000*(v-y) ∨ (u=x ∧ v=y)) :
    -90248617/421310 ≤ -7/10*(u-x) - 9/50*(v-y) ∧
    -7/10*(u-x) - 9/50*(v-y) < 26815471256457/297744411410 := by
  rcases ti with ⟨t1,t2⟩
  rcases be with ⟨b1,b2⟩
  rcases law with hp | ⟨rfl,rfl⟩ <;> constructor <;> linarith

end Network
#print axioms Network.weighted
#print axioms Network.contract
#print axioms Network.reciprocity
#print axioms Network.split
#print axioms Network.excluded
#print axioms Network.lunar
#print axioms Network.bounds
