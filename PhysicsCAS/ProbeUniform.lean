module

public import PhysicsCAS.ProbeMesh

/-! Uniformity for proportionate errors. The inverse radii are separate
variables. No control over the relative sizes of the new samples is used. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
@[expose] public section
noncomputable section
namespace PolynomialProbe.Robust.Relative
open Set Filter Metric
open scoped Topology

variable {ι : Type} {d : ℕ} {s : Finset ℝ} {f : ℝ → ℂ} {ρ : ℝ} {v : ι → ℂ}

def noisy (z e : ℂ) := z+‖z‖ • e

def safe (D : ℕ) (ρ : ℝ) (f : ℝ → ℂ) (s : Finset ℝ) :=
  ∀ p∈box, ∀ e : ℝ → ℂ, (∀ t, ‖e t‖≤ρ) →
    (∀ t∈s, test p D (noisy (f t) (e t))=0) → small D p

def top (p : Coeff) (d : ℕ) (z : ℂ) (w : ℝ) :=
  ∑ k ∈ Finset.range (d+1), w^(d-k) * block p k z

theorem top0 (p : Coeff) (d : ℕ) (z : ℂ) : top p d z 0 = block p d z := by
  unfold top
  rw [Finset.sum_range_succ,Finset.sum_eq_zero (s:=Finset.range d)]
  · simp
  intro i hi
  rw [zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_range.mp hi)),zero_mul]

theorem atRadius (p : Coeff) (d : ℕ) (z e : ℂ) (unit : ‖z‖=1) {R : ℝ} (hr : 0<R) :
    top p d (z+e) R⁻¹ = (R⁻¹)^d * test p (d+1) (noisy (R • z) e) := by
  have t : R⁻¹ • noisy (R • z) e = z+e := by
    rw [noisy,norm_smul,unit,mul_one,Real.norm_of_nonneg hr.le,smul_add,
      inv_smul_smul₀ hr.ne',inv_smul_smul₀ hr.ne']
  rw [top,test,Finset.mul_sum,←t]
  apply Finset.sum_congr rfl
  intro k hk
  rw [homogeneity,←mul_assoc,←pow_add,
    Nat.sub_add_cancel (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]

abbrev Data (ι : Type) := (Coeff × (ℝ ⊕ ι → ℂ)) × (ι → ℝ)

def region (ι : Type) (ρ : ℝ) : Set (Coeff × (ℝ ⊕ ι → ℂ)) :=
  box ×ˢ {e | ∀ i, e i∈closedBall (0:ℂ) ρ}

theorem bounded (ι : Type) (ρ : ℝ) : IsCompact (region ι ρ) :=
  (isCompact_pi_infinite (fun _ => isCompact_pi_infinite (fun _ => isCompact_Icc))).prod
    (isCompact_pi_infinite (fun _ => isCompact_closedBall ..))

def gate (d : ℕ) (f : ℝ → ℂ) (s : Finset ℝ) (v : ι → ℂ) : Set (Data ι) :=
  {p | small (d+1) p.1.1 ∨
    (∃ t∈s, test p.1.1 (d+1) (noisy (f t) (p.1.2 (.inl t)))≠0) ∨
      ∃ i, top p.1.1 d (v i+p.1.2 (.inr i)) (p.2 i)≠0}

theorem openGate (d : ℕ) (f : ℝ → ℂ) (s : Finset ℝ) (v : ι → ℂ) :
    IsOpen (gate d f s v) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p h
  change ∀ᶠ q in 𝓝 p, q∈gate d f s v
  rcases h with x|⟨t,ht,h⟩|⟨j,h⟩
  · have u : ∀ᶠ q in 𝓝 p, small (d+1) q.1.1 := by
      refine eventually_all.mpr fun k => eventually_all.mpr fun j => ?_
      have c : Continuous (fun q : Data ι => |q.1.1 k j|) := by fun_prop
      exact c.continuousAt.eventually (gt_mem_nhds (x k j))
    exact u.mono (fun _ a => Or.inl a)
  · have c : Continuous (fun q : Data ι =>
        test q.1.1 (d+1) (noisy (f t) (q.1.2 (.inl t)))) := by
      unfold test block noisy
      fun_prop
    exact (c.continuousAt.eventually_ne h).mono fun _ a => Or.inr (Or.inl ⟨t,ht,a⟩)
  have c : Continuous (fun q : Data ι => top q.1.1 d (v j+q.1.2 (.inr j)) (q.2 j)) := by
    unfold top block
    fun_prop
  exact (c.continuousAt.eventually_ne h).mono fun _ a => Or.inr (Or.inr ⟨j,a⟩)

theorem limitGate (old : safe d ρ f s) (new : shield d ρ v) :
    region ι ρ ×ˢ {(0 : ι → ℝ)} ⊆ gate d f s v := by
  rintro ⟨⟨p,e⟩,w⟩ ⟨⟨hp,he⟩,hw⟩
  have w0 : w=0 := hw
  subst w
  have bound (i) : ‖e i‖≤ρ := by simpa only [mem_closedBall,dist_zero_right] using he i
  by_cases x : ∃ i, block p d (v i+e (.inr i))≠0
  · obtain ⟨j,hj⟩ := x
    exact Or.inr (Or.inr ⟨j,by simpa only [Pi.zero_apply,top0] using hj⟩)
  push Not at x
  have zero := new p (fun i => e (.inr i)) (fun i => bound _) x
  by_cases y : ∃ t∈s, test p (d+1) (noisy (f t) (e (.inl t)))≠0
  · exact Or.inr (Or.inl y)
  push Not at y
  have prev : small d p := old p hp (fun t => e (.inl t)) (fun t => bound _) fun t ht => by
    simpa only [test_succ,zeroBlock zero,add_zero] using y t ht
  left
  intro k j
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ k.isLt) with u|u
  · exact prev ⟨_,u⟩ j
  change |p k.val j.val|<1
  have eq : p k.val j.val=p d j.val := congrArg (fun i => p i j.val) u
  rw [eq,zero _ (by omega),abs_zero]
  exact one_pos

theorem tolerance [Fintype ι] (old : safe d ρ f s) (new : shield d ρ v) :
    ∃ δ : ℝ, 0<δ ∧ ∀ w : ι → ℝ, (∀ j, |w j|<δ) →
      ∀ p∈box, ∀ e : ℝ ⊕ ι → ℂ, (∀ i, ‖e i‖≤ρ) → ((p,e),w)∈gate d f s v := by
  obtain ⟨u,y,_,yo,ku,zy,good⟩ := generalized_tube_lemma
    (bounded ι ρ) isCompact_singleton (openGate d f s v) (limitGate old new)
  obtain ⟨δ,hδ,incl⟩ := Metric.mem_nhds_iff.mp (yo.mem_nhds (zy (mem_singleton _)))
  refine ⟨δ,hδ,fun w hw p hp e he => good ⟨ku ⟨hp,?_⟩,incl ?_⟩⟩
  · intro i
    simpa only [mem_closedBall,dist_zero_right] using he i
  rw [mem_ball,dist_zero_right,pi_norm_lt_iff hδ]
  exact fun j => by simpa only [Real.norm_eq_abs] using hw j

end PolynomialProbe.Robust.Relative
