module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-! Stability of the finite real moment problem with multiplicities.
A separating polynomial changes sign whenever two sorted lists cross. -/
@[expose] public section
noncomputable section
namespace SortedMoments
open Finset
set_option maxHeartbeats 1600000

variable {ι : Type*} [Fintype ι] {a b : ι → ℝ} {ε : ℝ}

def cost (a b : ι → ℝ) (ε : ℝ) (p : ℝ → ℝ) (k : ℕ) : Prop :=
  ∀ j : ℕ, j+k < Fintype.card ι → ∃ f : ℝ → ℝ,
    (∀ x : ℝ, HasDerivAt f (x^j*p x) x) ∧
    |∑ i, (f (b i) - f (a i))| ≤ 2^k*ε

theorem start (he : 0 ≤ ε)
    (mom : ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι →
      |(∑ i, b i ^ k) - ∑ i, a i ^ k| ≤ ε)
    (s : ℝ) (hs : |s| = 1) : cost a b ε (fun _ => s) 0 := by
  intro j hj
  have ht : 1 ≤ ((j+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos j
  have hp : 0 < ((j+1:ℕ):ℝ) := by linarith
  refine ⟨fun x => (s/((j+1:ℕ):ℝ))*x^(j+1), ?_, ?_⟩
  · intro x
    convert ((hasDerivAt_pow (j+1) x).const_mul (s/((j+1:ℕ):ℝ))) using 1
    rw [Nat.add_sub_cancel]
    field_simp
  · simp only [sum_sub_distrib,←mul_sum, ←mul_sub,abs_mul,abs_div,hs,abs_of_pos hp,pow_zero,one_mul]
    apply le_trans (mul_le_mul_of_nonneg_left (mom (j+1) (by omega) (by omega)) (by positivity))
    exact mul_le_of_le_one_left he (one_div_le_one_div_of_le (by norm_num) ht |>.trans (by norm_num))

theorem flip {k : ℕ} {p : ℝ → ℝ} (h : cost a b ε p k)
    {c : ℝ} (hc : |c| ≤ 1) : cost a b ε (fun x => (c-x)*p x) (k+1) := by
  intro j hj
  obtain ⟨f, hf, uf⟩ := h j (by omega)
  obtain ⟨g, hg, ug⟩ := h (j+1) (by omega)
  refine ⟨fun x => c*f x - g x, ?_, ?_⟩
  · intro x
    convert ((hf x).const_mul c).sub (hg x) using 1
    ring
  · have hn : |c * ∑ i, (f (b i) - f (a i))| ≤ 2^k*ε := by
      rw [abs_mul]
      apply le_trans _ uf
      exact mul_le_of_le_one_left (abs_nonneg _) hc
    have e := abs_sub (c * ∑ i, (f (b i) - f (a i))) (∑ i, (g (b i) - g (a i)))
    apply le_trans _ (show |c * ∑ i, (f (b i) - f (a i)) - ∑ i, (g (b i) - g (a i))| ≤
        2^(k+1)*ε by rw [pow_succ];linarith)
    apply le_of_eq
    congr 1
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring

def sign (x y : ℝ) : ℝ := if x ≤ y then 1 else -1

def spans (a b : ι → ℝ) (s : Finset ι) (p : ℝ → ℝ) (k : ℕ) : Prop :=
  ∀ i ∈ s, ∀ x r : ℝ, 0 ≤ r → min (a i) (b i) + r ≤ x → x+r ≤ max (a i) (b i) →
    r^k ≤ sign (a i) (b i) * p x

def beyond (a b : ι → ℝ) (i : ι) (p : ℝ → ℝ) (k : ℕ) : Prop :=
  ∀ x r : ℝ, 0 ≤ r → min (a i) (b i) + r ≤ x → r^k ≤ sign (a i) (b i) * p x

variable [LinearOrder ι]

theorem separator (ma : Monotone a) (mb : Monotone b)
    (ha : ∀ i, |a i| ≤ 1) (hb : ∀ i, |b i| ≤ 1)
    (he : 0 ≤ ε)
    (mom : ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι →
      |(∑ i, b i ^ k) - ∑ i, a i ^ k| ≤ ε)
    (s : Finset ι) (hs : s.Nonempty) :
    ∃ (p : ℝ → ℝ) (k : ℕ), k < s.card ∧ cost a b ε p k ∧
      spans a b s p k ∧ beyond a b (s.max' hs) p k := by
  induction s using Finset.induction_on_max with
  | empty => simp at hs
  | insert i s h ih =>
    have hi : i ∉ s := fun hi => (lt_irrefl i) (h i hi)
    have heq : (insert i s).max' hs = i := by
      apply le_antisymm _ (le_max' _ i (mem_insert_self _ _))
      apply max'_le
      intro j hj
      rcases mem_insert.mp hj with e|m
      · exact e.le
      exact (h j m).le
    rw [heq,card_insert_of_notMem hi]
    by_cases hn : s.Nonempty
    · let l := s.max' hn
      have hl : l ∈ s := max'_mem _ _
      have lt := (h l hl).le
      obtain ⟨p,k,hk,hc,hsp,ht⟩ := ih hn
      change beyond a b l p k at ht
      by_cases eq : sign (a l) (b l) = sign (a i) (b i)
      · have ht' : beyond a b i p k := by
          intro x r hr hx
          rw [←eq]
          exact ht _ _ hr (le_trans (add_le_add_left ((ma.min mb) lt) _) hx)
        refine ⟨p,k,by omega,hc,?_,ht'⟩
        intro j hj x r hr hx hy
        rcases mem_insert.mp hj with e|m
        · subst j
          exact ht' _ _ hr hx
        exact hsp j m x r hr hx hy
      · let c := max (a l) (b l)
        have hca : |c| ≤ 1 := by
          unfold c
          rcases max_choice (a l) (b l) with e|e
          · rw [e];exact ha l
          · rw [e];exact hb l
        have sep : c ≤ min (a i) (b i) ∧ sign (a i) (b i) = -sign (a l) (b l) := by
          have aa := ma lt
          have bb := mb lt
          unfold c
          unfold sign at eq ⊢
          rw [max_le_iff,le_min_iff,le_min_iff]
          split_ifs at eq ⊢ <;> first | exact False.elim (eq rfl) | (norm_num; grind)
        let q := fun x => (c-x)*p x
        have ht' : beyond a b i q (k+1) := by
          intro x r hr hx
          have y := ht x r hr (le_trans (add_le_add_left ((ma.min mb) lt) _) hx)
          have z := mul_le_mul (show r ≤ x-c by linarith [sep.1]) y (by positivity)
            (show 0 ≤ x-c by linarith [sep.1])
          unfold q
          rw [sep.2,pow_succ]
          linarith
        refine ⟨q,k+1,by omega,flip hc hca,?_,ht'⟩
        intro j hj x r hr hx hy
        rcases mem_insert.mp hj with e|m
        · subst j
          exact ht' _ _ hr hx
        have hi' : max (a j) (b j) ≤ c := (ma.max mb) (le_max' _ j m)
        have t := hsp j m x r hr hx hy
        have z := mul_le_mul (show r ≤ c-x by linarith) t (by positivity)
          (show 0 ≤ c-x by linarith)
        unfold q
        rw [pow_succ]
        linarith
    · rw [not_nonempty_iff_eq_empty.mp hn]
      have hsign : |sign (a i) (b i)| = 1 := by unfold sign;split <;> simp
      have ht' : beyond a b i (fun _ => sign (a i) (b i)) 0 := by
        intro x r _ _
        unfold sign
        split <;> simp
      refine ⟨_,0,by simp,start he mom _ hsign,?_,ht'⟩
      intro j hj x r hr hx _
      simp only [mem_insert,notMem_empty,or_false] at hj
      subst j
      exact ht' x r hr hx

theorem interval {f p : ℝ → ℝ} (df : ∀ x, HasDerivAt f (p x) x)
    {x y r c : ℝ} (h : x < y)
    (lo : ∀ t, x < t → t < y → r ≤ c*p t) :
    r*(y-x) ≤ c * (f y-f x) := by
  obtain ⟨t,ht,e⟩ := exists_hasDerivAt_eq_slope f p h
    (fun t _ => (df t).continuousAt.continuousWithinAt) (fun t _ => df t)
  have g := lo t ht.1 ht.2
  rw [e,← mul_div_assoc,le_div_iff₀ (sub_pos.mpr h)] at g
  exact g

theorem separate {f p : ℝ → ℝ} (df : ∀ x, HasDerivAt f (p x) x)
    {x y : ℝ} {k : ℕ}
    (hs : ∀ t r : ℝ, 0 ≤ r → min x y + r ≤ t → t+r ≤ max x y →
      r^k ≤ sign x y * p t) :
    |y-x|/2 * (|y-x|/4)^k ≤ f y-f x := by
  let a := min x y
  let b := max x y
  let d := |y-x|
  have hd : b-a = d := by
    unfold a b d
    rcases le_total x y with l|l
    · rw [min_eq_left l,max_eq_right l,abs_of_nonneg (sub_nonneg.mpr l)]
    · rw [min_eq_right l,max_eq_left l,abs_of_nonpos (sub_nonpos.mpr l)];ring
  have eq : sign x y*(f b-f a) = f y-f x := by
    unfold a b sign
    split_ifs with lt
    · rw [min_eq_left lt,max_eq_right lt,one_mul]
    · rw [min_eq_right (le_of_not_ge lt),max_eq_left (le_of_not_ge lt)];ring
  by_cases h : y=x
  · simp [h]
  have pos : 0 < d := abs_pos.mpr (sub_ne_zero.mpr h)
  have low (t : ℝ) (u : a<t) (v : t<b) : 0 ≤ sign x y * p t :=
    le_trans (by positivity) (hs t 0 le_rfl (by change a + 0 ≤ t;linarith)
      (by change t+0 ≤ b;linarith))
  have lo := interval df (show a<a+d/4 by linarith)
    (fun t u v => low t u (by linarith))
  have hi := interval df (show b-d/4<b by linarith)
    (fun t u v => low t (by linarith) v)
  have mid := interval df (show a+d/4<b-d/4 by linarith)
    (fun t u v => hs t (d/4) (by positivity) u.le (by change t+d/4 ≤ b;linarith))
  rw [show b-d/4-(a+d/4)=d/2 by linarith] at mid
  change d/2*(d/4)^k ≤ _
  linarith

/-- Sharp exponent, without assuming distinct roots. -/
theorem stability (ma : Monotone a) (mb : Monotone b)
    (ha : ∀ i, |a i| ≤ 1) (hb : ∀ i, |b i| ≤ 1)
    (he : 0 ≤ ε)
    (mom : ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card ι →
      |(∑ i, b i ^ k) - ∑ i, a i ^ k| ≤ ε) (i : ι) :
    |b i - a i| ^ Fintype.card ι ≤ 2*8^(Fintype.card ι - 1)*ε := by
  obtain ⟨p,k,hk,hc,hsp,_⟩ := separator ma mb ha hb he mom univ ⟨i,mem_univ _⟩
  rw [card_univ] at hk
  obtain ⟨f,hf,upper⟩ := hc 0 (by omega)
  simp only [pow_zero,one_mul] at hf
  have lo (j : ι) := separate hf (hsp j (mem_univ _))
  have v : f (b i) - f (a i) ≤ 2^k*ε := by
    apply le_trans _ ((le_abs_self _).trans upper)
    exact single_le_sum (f:=fun j => f (b j)-f (a j))
      (fun j _ => le_trans (by positivity) (lo j)) (mem_univ _)
  let d := |b i-a i|
  have h : d/2*(d/4)^k ≤ 2^k*ε := (lo i).trans v
  have gap : d ≤ 2 := le_trans (abs_sub _ _) (by linarith [ha i,hb i])
  have pos : 0 ≤ d := abs_nonneg _
  have base : d^(k+1) ≤ 2*8^k*ε := by
    rw [pow_succ,show (8:ℝ)=2*4 by norm_num,mul_pow]
    rw [div_pow] at h
    field_simp at h
    linarith
  let m := Fintype.card ι - (k+1)
  have ext : Fintype.card ι = k+1+m := by unfold m;omega
  change d ^ Fintype.card ι ≤ _
  rw [ext,pow_add,show k+1+m-1=k+m by omega,pow_add (8:ℝ)]
  apply le_trans (mul_le_mul base (pow_le_pow_left₀ pos
    (gap.trans (by norm_num : (2:ℝ) ≤ 8)) m) (by positivity) (by positivity))
  exact le_of_eq (by ring)

end SortedMoments
