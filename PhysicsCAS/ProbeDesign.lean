module

public import PhysicsCAS.ProbeUniform

/-! Finite designs for any path with arbitrarily large samples along
each ray from the origin. Times may depend on the path and the target
order, but do not depend on the errors or the coefficients. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace PolynomialProbe.Robust.Relative
open Set Real CurvatureProbe

def Radial (f : ℝ → ℂ) (T : Set ℝ) :=
  ∀ z : ℂ, ‖z‖=1 → ∀ B : ℝ, 0<B → ∃ t∈T, ∃ R : ℝ, B<R ∧ f t=R • z

variable {ι : Type} {d q : ℕ} {s : Finset ℝ} {f : ℝ → ℂ} {T : Set ℝ}
  {a ρ θ : ℝ} {v : ι → ℂ}

theorem rays (sweep : Sweep f a) : Radial f (Ioo a 0) := by
  intro z hz B pos
  obtain ⟨t,ht,b,r,angle⟩ := sweep 0 z hz (-1) B (by norm_num) pos
  rw [sub_zero] at r angle
  have le : t^2 ≤ 1 := by nlinarith only [ht.2,b]
  have large := r.trans_le (mul_le_of_le_one_left (norm_nonneg _) le)
  have nz : (‖f t‖:ℂ)≠0 := by exact_mod_cast (pos.trans large).ne'
  exact ⟨t,ht,_,large,by rw [Complex.real_smul,mul_comm]; exact (div_eq_iff nz).mp angle⟩

theorem row [Fintype ι] (path : Radial f T) (loc : ↑s ⊆ T) (old : safe d ρ f s)
    (unit : ∀ i, ‖v i‖=1) (new : shield d ρ v) :
    ∃ u : Finset ℝ, ↑u ⊆ T ∧ u.card ≤ s.card + Fintype.card ι ∧ safe (d+1) ρ f u := by
  obtain ⟨δ,hδ,good⟩ := tolerance old new
  choose t inside R radii eq using (fun i => path _ (unit i) _ (inv_pos.mpr hδ))
  have pos (i) := (inv_pos.mpr hδ).trans (radii i)
  have tiny (j) : |(R j)⁻¹|<δ := by
    rw [abs_of_pos (inv_pos.mpr (pos j))]
    simpa only [inv_inv] using (inv_lt_inv₀ (pos j) (inv_pos.mpr hδ)).mpr (radii j)
  let u := s ∪ Finset.univ.image t
  have prev {x} (hx : x∈s) : x∈u := Finset.mem_union.mpr (Or.inl hx)
  have curr (i) : t i∈u := Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
    ⟨i,Finset.mem_univ _,rfl⟩))
  refine ⟨u,?_,?_,?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with w|w
    · exact loc w
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp w
    exact inside i
  · exact (Finset.card_union_le ..).trans (Nat.add_le_add_left
      (Finset.card_image_le.trans_eq (Finset.card_univ)) _)
  intro p hp e he zero
  let err : ℝ ⊕ ι → ℂ := Sum.elim e (e ∘ t)
  have bound (i) : ‖err i‖≤ρ := by cases i <;> exact he _
  rcases good _ tiny _ hp err bound with small|⟨x,hx,q⟩|⟨j,q⟩
  · exact small
  · exact (q (zero x (prev hx))).elim
  apply False.elim
  apply q
  have y := zero _ (curr j)
  rw [eq] at y
  change top p d (v j+e (t j)) (R j)⁻¹ = 0
  rw [atRadius _ _ _ _ (unit j) (pos j),y,mul_zero]

theorem mono_sector {k : ℕ} (hk : 0<k) (hd : k≤d) : sector d≤sector k :=
  div_le_div_of_nonneg_left pi_pos.le (by positivity) (by exact_mod_cast hd)

theorem one (path : Radial f T) (θ : ℝ) :
    ∃ s : Finset ℝ, ↑s ⊆ T ∧ s.card≤1 ∧ safe 1 (sin θ) f s := by
  have base : safe 0 (sin θ) f ∅ := fun _ _ _ _ _ k => Fin.elim0 k
  let z := fun _ : Unit => ray 0
  have new : shield 0 (sin θ) z := by
    intro p e _ zero k hk
    have a : k=0 := by omega
    simpa [a,block] using zero ()
  obtain ⟨s,l,c,r⟩ := row path (Finset.coe_empty ▸ empty_subset _) base
    (fun _ => unit _) new
  exact ⟨s,l,by simpa using c,r⟩

/-- All but the last row can be sampled at the dimension bound. -/
theorem prior (path : Radial f T) (hd : 0<d) (ht : 0≤θ) (short : θ<π/2)
    (gap : 2*θ<sector d) :
    ∃ s : Finset ℝ, ↑s ⊆ T ∧ s.card≤offset d ∧ safe d (sin θ) f s := by
  induction d,hd using Nat.le_induction with
  | base => exact one path θ
  | succ d hd ih =>
    obtain ⟨s,l,c,r⟩ := ih (gap.trans_le (mono_sector hd (Nat.le_succ _)))
    have step : 2*θ < (↑(1:ℕ):ℝ)*sector (d*1+1) := by simpa using gap
    have new := mesh_shield hd ht short step
    obtain ⟨u,m,b,z⟩ := row path l r (fun _ => unit _) new
    refine ⟨u,m,b.trans ?_,z⟩
    rw [Fintype.card_fin,offset,mul_one]
    exact Nat.add_le_add_right c _

theorem design (path : Radial f T) (hd : 0<d) (ht : 0≤θ) (short : θ<π/2)
    (gap : 2*θ<sector d) (grid : 2*θ<q*sector (d*q+1)) :
    ∃ s : Finset ℝ, ↑s ⊆ T ∧ s.card≤offset d + (d*q+1) ∧ safe (d+1) (sin θ) f s := by
  obtain ⟨s,l,c,r⟩ := prior path hd ht short gap
  have new := mesh_shield hd ht short grid
  obtain ⟨u,m,b,z⟩ := row path l r (fun _ => unit _) new
  refine ⟨u,m,b.trans ?_,z⟩
  rw [Fintype.card_fin]
  exact Nat.add_le_add_right c _

end PolynomialProbe.Robust.Relative
