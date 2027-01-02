module

public import PhysicsCAS.ProbeCycle

/-! From arc covers to adversarial data, including all possible samples
on the zero vector. Homogeneous tests need strictly more angular information
than d arbitrary lines can provide. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace PolynomialProbe.Robust.Relative
open Set Real

variable {α : Type} {z : α → ℂ} {d : ℕ} {ρ θ : ℝ}

def stableForm (d : ℕ) (ρ : ℝ) (z : α → ℂ) :=
  ∀ p : Coeff, ∀ y : α → ℂ, (∀ t, ‖y t-z t‖≤ρ*‖z t‖) →
    (∀ t, block p d (y t)=0) → ∀ j≤d, p d j=0

theorem projectArc (pos : 0≤θ) (bound : θ≤π/2) (x : ℂ) (b : ℝ) (m : ℤ)
    (loc : x.arg+m*π∈Icc b (b+2*θ)) :
    ∃ r : ℝ, ‖r • ray (b+θ)-x‖≤sin θ*‖x‖ := by
  apply project_direction x (b+θ) (-m) pos bound
  rw [Int.cast_neg,abs_le]
  constructor <;> linarith only [loc.1,loc.2]

def coeffs (w : Fin (d+1) → ℝ) : Coeff :=
  fun _ j => if h : j<d+1 then w ⟨j,h⟩ else 0

def lineValues (b : Fin d → ℂ) : (Fin (d+1) → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun w i := block (coeffs w) d (b i)
  map_add' u v := by
    have l (k j : ℕ) : coeffs (u+v) k j=coeffs u k j + coeffs v k j := by
      unfold coeffs; split <;> simp
    funext i
    simp only [block,l,Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' c u := by
    have l (k j : ℕ) : coeffs (c • u) k j=c * coeffs u k j := by
      unfold coeffs; split <;> simp
    funext i
    simp only [RingHom.id_apply,block,l,Pi.smul_apply,smul_eq_mul,
      Finset.mul_sum,mul_assoc]

theorem noCover (pos : 0≤θ) (bound : θ≤π/2) (h : stableForm d (sin θ) z) :
    ¬Arc.Covered (fun t => (z t).arg) (2*θ) d := by
  rintro ⟨b,cover⟩
  choose i m loc using cover
  choose r close using (fun t => projectArc pos bound (z t) (b (i t)) (m t) (loc t))
  let v := fun j => ray (b j+θ)
  have inj : Function.Injective (lineValues v) := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    have atLine (j) : block (coeffs w) d (v j)=0 := congrFun hw j
    have zero := h (coeffs w) (fun t => r t • v (i t)) close (fun t => by
      rw [homogeneity,atLine,mul_zero])
    funext j
    simpa [coeffs,Nat.le_of_lt_succ j.isLt] using zero j.val (Nat.le_of_lt_succ j.isLt)
  have le : d+1≤d := by simpa using LinearMap.finrank_le_finrank_of_injective inj
  omega

theorem lowerForm [Fintype α] [Nonempty α] (pos : 0≤ρ) (bound : ρ≤1)
    (h : stableForm d ρ z) :
    ∃ q : ℕ, 0<q ∧ d*q+1≤Fintype.card α ∧ 2*arcsin ρ<q*sector (d*q+1) := by
  have he : sin (arcsin ρ)=ρ := sin_arcsin (by linarith) bound
  have ht := arcsin_nonneg.mpr pos
  exact Arc.obstruction (by positivity) (noCover ht (arcsin_le_pi_div_two _) (he.symm ▸ h))

theorem upperForm (hd : 0<d) (pos : 0≤ρ) (small : ρ<threshold d)
    (q : ℕ) (grid : 2*arcsin ρ<q*sector (d*q+1)) :
    stableForm d ρ (mesh (d*q+1)) := by
  obtain ⟨ht,short,eq,_⟩ := below hd pos small
  have h := mesh_shield hd ht short grid
  rw [eq] at h
  intro p y noise zero
  refine h p (fun i => y i - mesh _ i) (fun i => ?_) (fun i => ?_)
  · simpa only [mesh,unit,mul_one] using noise i
  rw [add_sub_cancel]
  exact zero i

end PolynomialProbe.Robust.Relative
