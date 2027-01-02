module

public import PhysicsCAS.ProbeRays

/-! One nested experiment for all degrees, stable to any prescribed finite
absolute input errors. The order of quantifiers is part of the statement. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace PolynomialProbe.Robust
open Set Filter CurvatureProbe
open scoped Topology

variable {f : ℝ → ℂ} {a : ℝ} {E : ℕ → ℝ}

def Stage (f : ℝ → ℂ) (a : ℝ) (E : ℕ → ℝ) (d : ℕ) (τ : ℕ → ℝ) : Prop :=
  Times a (offset d) τ ∧ ready d E (f ∘ τ)

theorem start : Stage f a E 0 (fun _ => 0) := by
  constructor
  · intro i hi
    exact False.elim (Nat.not_lt_zero _ hi)
  · intro _ _ _ _ _ k
    exact Fin.elim0 k

theorem advance (h : Sweep f a) (d : ℕ) (τ : {t // Stage f a E d t}) :
    ∃ ρ : {t // Stage f a E (d+1) t}, ∀ i<offset d, ρ.val i=τ.val i := by
  obtain ⟨B,positive,take⟩ := extendRow τ.property.2
  obtain ⟨v,w,l,r⟩ := schedule h τ.property.1 positive
  have ok : Stage f a E (d+1) v := ⟨l _,take _ (fun i hi => congrArg f (w i hi))
    (fun j => r j.val)⟩
  exact ⟨⟨v,ok⟩,w⟩

theorem allStages (h : Sweep f a) (E : ℕ → ℝ) :
    ∃ τ, ∀ d, Stage f a E d τ := by
  let S := fun d => {t // Stage f a E d t}
  choose next rule using (advance (E:=E) h)
  let path : ∀ d, S d := Nat.rec (motive:=S) ⟨_,start⟩ next
  have stable (i d k : ℕ) (bound : i<offset d) (u : d≤k) :
      (path k).val i=(path d).val i := by
    induction k,u using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      exact (rule k (path k) i (bound.trans_le (offset_mono.monotone hk))).trans ih
  let τ := fun i => (path (i+1)).val i
  have agree (d i : ℕ) (hi : i<offset d) : τ i=(path d).val i := by
    have l := lt_of_lt_of_le (Nat.lt_succ_self i) (offset_large (i+1))
    exact (stable i (i+1) (max d (i+1)) l (le_max_right ..)).symm.trans
      (stable i d _ hi (le_max_left ..))
  refine ⟨τ,fun d => ⟨?_,preserve (path d).property.2 (fun i hi => congrArg f (agree d i hi))⟩⟩
  intro i hi
  rw [agree d i hi]
  obtain ⟨k,p,u⟩ := (path d).property.1 i hi
  exact ⟨k,p,fun j hj => by rw [agree d j (hj.trans hi)]; exact u j hj⟩

def Successful (f : ℝ → ℂ) (a : ℝ) (E : ℕ → ℝ) (τ : ℕ → ℝ) :=
  StrictMono τ ∧ (∀ n, τ n∈Ioo a 0) ∧ Tendsto τ atTop (𝓝[<] 0) ∧
    ∀ d : ℕ, rank (d+1) E (f ∘ τ)

theorem stableSampling (h : Sweep f a) (E : ℕ → ℝ) :
    ∃ τ, Successful f a E τ := by
  obtain ⟨τ,l⟩ := allStages h E
  have atTime (i : ℕ) := (l (i+1)).1 i
    (lt_of_lt_of_le (Nat.lt_succ_self i) (offset_large _))
  refine ⟨τ,fun _ _ q => (atTime _).2.2 _ q,fun i => (atTime i).1,
    ?_,fun d => fullRank (l (d+1)).2⟩
  have lim : Tendsto cutoff atTop (𝓝 0) := by
    unfold cutoff
    simpa only [neg_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).neg
  exact tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le lim tendsto_const_nhds
      (fun n => (atTime n).2.1.le) (fun n => (atTime n).1.2.le),
      Eventually.of_forall (fun n => (atTime n).1.2)⟩

end PolynomialProbe.Robust
