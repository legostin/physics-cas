module

public import PhysicsCAS.ProbeBasis

/-! A uniform stability step over all previous errors and normalized coefficients.
The next row need only be sufficiently far out along the chosen rays. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
@[expose] public section
noncomputable section
namespace PolynomialProbe.Robust
open Set Filter Metric
open scoped Topology

def box : Set Coeff := {p | ∀ k j, p k j∈Icc (-1:ℝ) 1}

def disturbances (E : ℕ → ℝ) : Set Errors :=
  {e | ∀ n, e n∈closedBall 0 (E n)}

theorem compact (E : ℕ → ℝ) : IsCompact (box ×ˢ disturbances E) :=
  (isCompact_pi_infinite (fun _ => isCompact_pi_infinite (fun _ => isCompact_Icc))).prod
    (isCompact_pi_infinite (fun _ => isCompact_closedBall ..))

def small (D : ℕ) (p : Coeff) :=
  ∀ k : Fin D, ∀ j : Fin (k.val+1), |p k j| < 1

def ready (D : ℕ) (E : ℕ → ℝ) (z : ℕ → ℂ) : Prop :=
  ∀ p∈box, ∀ e∈disturbances E, (∀ i<offset D, test p D (z i + e i)=0) → small D p

abbrev Params (d : ℕ) := (Coeff × Errors) × (Fin (d+1) → ℝ)

def guard (d : ℕ) (z : ℕ → ℂ) : Set (Params d) :=
  {p | small (d+1) p.1.1 ∨
    (∃ i<offset d, test p.1.1 (d+1) (z i+p.1.2 i)≠0) ∨
      ∃ j : Fin (d+1),
        scaled p.1.1 d j (p.1.2 (offset d+j.val)) (p.2 j)≠0}

theorem openGuard (d : ℕ) (z : ℕ → ℂ) : IsOpen (guard d z) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p h
  change ∀ᶠ q in 𝓝 p, q∈guard d z
  rcases h with v|⟨i,hi,h⟩|⟨j,h⟩
  · have u : ∀ᶠ q in 𝓝 p, small (d+1) q.1.1 := by
      refine eventually_all.mpr fun k => eventually_all.mpr fun j => ?_
      have c : Continuous (fun q : Params d => |q.1.1 k j|) := by fun_prop
      exact c.continuousAt.eventually (gt_mem_nhds (v k j))
    exact u.mono (fun _ x => Or.inl x)
  · have c : Continuous (fun q : Params d => test q.1.1 (d+1) (z i+q.1.2 i)) := by
      unfold test block
      fun_prop
    exact (c.continuousAt.eventually_ne h).mono fun _ x => Or.inr (Or.inl ⟨i,hi,x⟩)
  have c : Continuous (fun q : Params d =>
      scaled q.1.1 d j (q.1.2 (offset d+j.val)) (q.2 j)) := by
    unfold scaled block
    fun_prop
  exact (c.continuousAt.eventually_ne h).mono fun _ x => Or.inr (Or.inr ⟨j,x⟩)

variable {d : ℕ} {E : ℕ → ℝ} {z : ℕ → ℂ}

theorem atInfinity (h : ready d E z) :
    (box ×ˢ disturbances E) ×ˢ {(0 : Fin (d+1) → ℝ)} ⊆ guard d z := by
  rintro ⟨⟨p,e⟩,w⟩ ⟨⟨hp,he⟩,hw⟩
  have w0 : w=0 := hw
  subst w
  by_cases v : ∃ j : Fin (d+1), block p d (dir j) ≠ 0
  · obtain ⟨j,hj⟩ := v
    exact Or.inr (Or.inr ⟨j,by simpa only [Pi.zero_apply,leading] using hj⟩)
  push Not at v
  have zero := detect v
  by_cases t : ∃ i<offset d, test p (d+1) (z i+e i)≠0
  · exact Or.inr (Or.inl t)
  push Not at t
  have prev : small d p := h p hp e he fun i hi => by
    simpa only [test_succ,zeroBlock zero,add_zero] using t i hi
  left
  intro k j
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ k.isLt) with u|u
  · exact prev ⟨_,u⟩ j
  change |p k.val j.val|<1
  have eq : p k.val j.val=p d j.val := congrArg (fun i => p i j.val) u
  rw [eq,zero _ (by omega),abs_zero]
  exact one_pos

theorem tolerance (h : ready d E z) :
    ∃ δ : ℝ, 0<δ ∧ ∀ w : Fin (d+1) → ℝ, (∀ j, |w j|<δ) →
      ∀ p∈box, ∀ e∈disturbances E, ((p,e),w)∈guard d z := by
  obtain ⟨u,v,_,vo,ku,zv,safe⟩ := generalized_tube_lemma
    (compact E) isCompact_singleton (openGuard d z) (atInfinity h)
  obtain ⟨δ,hδ,incl⟩ := Metric.mem_nhds_iff.mp (vo.mem_nhds (zv (mem_singleton _)))
  refine ⟨δ,hδ,fun w hw p hp e he => safe ⟨ku ⟨hp,he⟩,incl ?_⟩⟩
  rw [mem_ball,dist_zero_right,pi_norm_lt_iff hδ]
  exact fun j => by simpa only [Real.norm_eq_abs] using hw j

end PolynomialProbe.Robust
