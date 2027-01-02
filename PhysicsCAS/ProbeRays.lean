module

public import PhysicsCAS.ProbeRank

/-! Sampling ordered rays arbitrarily late. Every proposed calendar
may be outpaced, but the actual times depend on the path. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace PolynomialProbe.Robust
open Set CurvatureProbe

variable {f : ℝ → ℂ} {a b B : ℝ}

theorem hit (h : Sweep f a) (hb : b<0) (hB : 0<B) (j : ℕ) :
    ∃ t, t∈Ioo a 0 ∧ b<t ∧ ∃ r : ℝ, B<r ∧ f t=r • dir j := by
  let v := dir j
  have hv : v ≠ 0 := fun p => by simpa [v,dir] using congrArg Complex.re p
  have pos := norm_pos_iff.mpr hv
  have unit : ‖v/↑‖v‖‖=1 := by
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg pos.le,div_self pos.ne']
  obtain ⟨t,ht,k,u,w⟩ := h 0 _ unit (max b (-1)) (B*‖v‖)
    (max_lt hb (by norm_num)) (mul_pos hB pos)
  rw [sub_zero] at u w
  have small : t^2 ≤ 1 := by nlinarith only [ht.2,(max_lt_iff.mp k).2]
  have p := u.trans_le (mul_le_of_le_one_left (norm_nonneg _) small)
  have r := (mul_pos hB pos).trans p
  refine ⟨t,ht,(max_lt_iff.mp k).1,‖f t‖/‖v‖,(lt_div_iff₀ pos).mpr p,?_⟩
  have z : (‖f t‖:ℂ)≠0 := by exact_mod_cast r.ne'
  rw [Complex.real_smul,Complex.ofReal_div]
  exact ((div_eq_iff z).mp w).trans (by change v / _ * _ = _ * v; ring)

def Times (a : ℝ) (N : ℕ) (τ : ℕ → ℝ) :=
  ∀ i<N, τ i∈Ioo a 0 ∧ cutoff i < τ i ∧ ∀ k < i, τ k < τ i

theorem tailRays (h : Sweep f a) (hb : b<0) (hB : 0<B) (N : ℕ) :
    ∃ ρ : ℕ → ℝ, StrictMono ρ ∧ ∀ j, ρ j∈Ioo a 0 ∧ b<ρ j ∧
      cutoff (N+j)<ρ j ∧ ∃ r : ℝ, B<r ∧ f (ρ j)=r • dir j := by
  let I := {t : ℝ // t<0}
  have rule (j : ℕ) (p : I) : ∃ q : I, a<q.val ∧ p.val<q.val ∧ cutoff (N+j)<q.val ∧
      ∃ r : ℝ, B<r ∧ f q.val=r • dir j := by
    obtain ⟨t,ht,lt,s⟩ := hit h (max_lt p.property (below (N+j))) hB j
    exact ⟨⟨t,ht.2⟩,ht.1,(max_lt_iff.mp lt).1,(max_lt_iff.mp lt).2,s⟩
  choose step law using rule
  let t : ℕ → I := Nat.rec (motive:=fun _ => I) ⟨b,hb⟩ step
  have rising : StrictMono (fun j => (t j).val) :=
    strictMono_nat_of_lt_succ fun j => (law j (t j)).2.1
  refine ⟨fun j => (t (j+1)).val,fun _ _ q => rising (Nat.succ_lt_succ q),fun j => ?_⟩
  exact ⟨⟨(law j (t j)).1,(t (j+1)).property⟩,rising (Nat.zero_lt_succ j),(law j (t j)).2.2⟩

theorem schedule (h : Sweep f a) {N : ℕ} {τ : ℕ → ℝ} (now : Times a N τ) (hB : 0<B) :
    ∃ ρ : ℕ → ℝ, (∀ i<N, ρ i=τ i) ∧ (∀ k, Times a k ρ) ∧
      ∀ j, ∃ r : ℝ, B<r ∧ f (ρ (N+j))=r • dir j := by
  obtain ⟨b,hb,last⟩ : ∃ b : ℝ, b<0 ∧ ∀ i<N, τ i≤b := by
    by_cases z : N=0
    · exact ⟨-1,by norm_num,by intro k hk; omega⟩
    have u : N-1<N := by omega
    refine ⟨τ (N-1),(now _ u).1.2,fun i hi => ?_⟩
    rcases lt_or_eq_of_le (show i ≤ N-1 by omega) with l|rfl
    · exact ((now _ u).2.2 i l).le
    exact le_rfl
  obtain ⟨v,m,w⟩ := tailRays h hb hB N
  let ρ := fun i => if i<N then τ i else v (i-N)
  have old (i) (u : i<N) : ρ i=τ i := by simp [ρ,u]
  have future (j) : ρ (N+j)=v j := by simp [ρ]
  refine ⟨ρ,old,?_,fun j => by rw [future]; exact (w j).2.2.2⟩
  intro k i _
  by_cases q : i<N
  · rw [old i q]
    exact ⟨(now i q).1,(now i q).2.1,fun l u => by
      rw [old l (u.trans q)]; exact (now i q).2.2 l u⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt q)
  rw [future]
  refine ⟨(w j).1,(w j).2.2.1,fun l hl => ?_⟩
  by_cases u : l<N
  · rw [old _ u]
    exact (last l u).trans_lt (w j).2.1
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt u)
  rw [future]
  exact m (by omega)

end PolynomialProbe.Robust
