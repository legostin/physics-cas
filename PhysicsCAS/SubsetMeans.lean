module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! An upper bound for the mean of geometric means on subsets of fixed cardinality. -/
@[expose] public section
noncomputable section
namespace SubsetMeans
open Real Finset
set_option maxHeartbeats 2200000

def H (c x : ℝ) := exp x + exp (-x/c)

def slope (c x : ℝ) := exp x - exp (-x/c)/c

theorem support (c x y : ℝ) : H c x + slope c x * (y-x) ≤ H c y := by
  have e (a b : ℝ) : exp a * (b-a+1) ≤ exp b := by
    have u := mul_le_mul_of_nonneg_left (add_one_le_exp (b-a)) (exp_pos a).le
    rwa [← exp_add,add_sub_cancel] at u
  unfold H slope
  convert add_le_add (e x y) (e (-x/c) (-y/c)) using 1
  ring

theorem increasing {c x : ℝ} (hc : 1 ≤ c) (hx : 0 ≤ x) : 0 ≤ slope c x := by
  have h : 0 < c := by linarith
  have a : -x/c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) h.le
  unfold slope
  apply sub_nonneg.mpr
  apply (div_le_self (exp_pos _).le hc).trans
  exact exp_le_exp.mpr (by linarith)

theorem compare {c u x : ℝ} (hc : 1 ≤ c) (hx : x ≤ 0)
    (h : -x ≤ u*c) : H c x ≤ H c u := by
  have cp : 0 < c := by linarith
  let v := -x/c
  have vp : 0 ≤ v := div_nonneg (by linarith) cp.le
  have vu : v ≤ u := (div_le_iff₀ cp).mpr h
  have m : x ≤ -v/c := by
    rw [le_div_iff₀ cp]
    have ve : v*c = -x := div_mul_cancel₀ _ cp.ne'
    nlinarith [mul_nonneg (neg_nonneg.mpr hx) (sub_nonneg.mpr hc),
      mul_nonneg vp (sub_nonneg.mpr hc)]
  calc
    H c x ≤ H c v := by unfold H; rw [add_comm]; exact add_le_add le_rfl (exp_le_exp.mpr m)
    _ ≤ H c u := le_trans (le_add_of_nonneg_right
      (mul_nonneg (increasing hc vp) (sub_nonneg.mpr vu))) (support c v u)

variable {ι : Type*}

theorem sum_div (s : Finset ι) (f : ι → ℝ) (c : ℝ) :
    (∑ i ∈ s, f i)/c = ∑ i ∈ s, f i/c := by simp only [div_eq_mul_inv,sum_mul]

theorem balance (s : Finset ι) (a : ι → ℝ) (c : ℝ) (hc : 1 ≤ c)
    (hn : (s.card : ℝ) ≤ c + 1) (ha : ∑ i ∈ s, a i = 0) :
    0 ≤ ∑ i ∈ s, a i * H c (a i) := by
  let p := s.filter (fun i => 0 < a i)
  let b := s.filter (fun i => ¬ 0 < a i)
  have cp : 0 < c := by linarith
  have card : (p.card : ℝ) ≤ c := by
    by_cases w : s.Nonempty
    · have ss : p ⊂ s := by
        refine ⟨filter_subset _ _,fun h => ?_⟩
        have he : 0 < ∑ i ∈ s, a i := sum_pos (fun i hi => (mem_filter.mp (h hi)).2) w
        exact he.ne' ha
      have hp : (p.card : ℝ) + 1 ≤ s.card := by
        exact_mod_cast Nat.succ_le_of_lt (card_lt_card ss)
      linarith
    · have : s = ∅ := not_nonempty_iff_eq_empty.mp w
      simp [p,this,cp.le]
  let S := ∑ i ∈ p, a i
  let u := S/c
  have sp : 0 ≤ S := sum_nonneg fun i hi => (mem_filter.mp hi).2.le
  have up : 0 ≤ u := div_nonneg sp cp.le
  have sc : u*c = S := div_mul_cancel₀ _ cp.ne'
  have neg : ∑ i ∈ b, a i = -S := by
    have w : S + (∑ i ∈ b, a i) = 0 :=
      (sum_filter_add_sum_filter_not s (fun i => 0 < a i) a).trans ha
    linarith
  have first : 0 ≤ ∑ i ∈ p, a i * (a i-u) := by
    simp only [mul_sub,sum_sub_distrib,←sum_mul,←sq]
    have q : S^2 ≤ c * ∑ i ∈ p, a i^2 :=
      (sq_sum_le_card_mul_sum_sq (s:=p) (f:=a)).trans
        (mul_le_mul_of_nonneg_right card (sum_nonneg fun i _ => sq_nonneg _))
    change 0 ≤ (∑ i ∈ p, a i^2) - S*u
    apply nonneg_of_mul_nonneg_right _ cp
    rw [mul_comm c,sub_mul,mul_assoc S,sc]
    nlinarith
  have left : S * H c u ≤ ∑ i ∈ p, a i * H c (a i) := by
    calc
      _ ≤ S * H c u + slope c u * ∑ i ∈ p, a i * (a i-u) :=
        le_add_of_nonneg_right (mul_nonneg (increasing hc up) first)
      _ ≤ _ := by
        dsimp [S]
        rw [sum_mul,mul_sum,←sum_add_distrib]
        apply sum_le_sum
        intro i hi
        convert mul_le_mul_of_nonneg_left (support c u (a i)) (mem_filter.mp hi).2.le using 1
        ring
  have right : -S * H c u ≤ ∑ i ∈ b, a i * H c (a i) := by
    conv_lhs => rw [←neg,sum_mul]
    apply sum_le_sum
    intro i hi
    have h : a i ≤ 0 := le_of_not_gt (mem_filter.mp hi).2
    have g : -a i ≤ u*c := by
      rw [sc,← neg_le_neg_iff,neg_neg,←neg]
      have hm := single_le_sum (f:=fun j => -a j)
        (fun j hj => neg_nonneg.mpr (le_of_not_gt (mem_filter.mp hj).2)) hi
      simpa only [sum_neg_distrib,neg_le_neg_iff] using hm
    exact mul_le_mul_of_nonpos_left (compare hc h g) h
  rw [← sum_filter_add_sum_filter_not s (fun i => 0 < a i)]
  exact (show 0 ≤ S * H c u + -S * H c u by linarith).trans (add_le_add left right)


/-- The estimate for omitting one variable, normalized to geometric mean 1. -/
theorem centered (s : Finset ι) (a : ι → ℝ) (c : ℝ) (hc : 1 ≤ c)
    (hn : (s.card : ℝ) ≤ c + 1) (ha : ∑ i ∈ s, a i = 0) :
    c * (∑ i ∈ s, exp (-a i/c)) ≤ (∑ i ∈ s, exp (a i)) + s.card * (c-1) := by
  let f (t : ℝ) := ∑ i ∈ s, (exp (t*a i) - c*exp (-(t*a i)/c))
  let g (t : ℝ) := ∑ i ∈ s, a i * H c (t*a i)
  have cp : 0 < c := by linarith
  have der (t : ℝ) : HasDerivAt f (g t) t := by
    unfold f g
    apply HasDerivAt.fun_sum
    intro i _
    have d := (hasDerivAt_id' t).mul_const (a i)
    convert d.exp.sub (((d.neg.div_const c).exp).const_mul c) using 1
    unfold H
    simp only [Pi.neg_apply]
    field_simp
    ring
  have m : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun t _ => (der t).continuousAt.continuousWithinAt)
      (fun t _ => (der t).hasDerivWithinAt)
    intro t ht
    rw [interior_Ici] at ht
    have tp : 0 < t := ht
    apply nonneg_of_mul_nonneg_right _ tp
    have z := balance s (fun i => t*a i) c hc hn (by rw [← mul_sum,ha,mul_zero])
    dsimp [g]
    simpa only [mul_sum, mul_assoc] using z
  have b := m (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr zero_le_one) zero_le_one
  simp only [f,zero_mul,neg_zero,zero_div,exp_zero,mul_one,sum_const,nsmul_eq_mul,
    one_mul,sum_sub_distrib,←mul_sum] at b
  linarith


def mean (s : Finset ι) (a : ι → ℝ) : ℝ := (∑ i ∈ s, a i)/s.card

def geo (s : Finset ι) (a : ι → ℝ) : ℝ := exp (mean s a)

def arith (s : Finset ι) (a : ι → ℝ) : ℝ := mean s (fun i => exp (a i))

theorem scale (s : Finset ι) (a : ι → ℝ) (h : 0 < s.card) :
    s.card * mean s a = ∑ i ∈ s, a i :=
  mul_div_cancel₀ _ (by exact_mod_cast h.ne')

variable [DecidableEq ι]

theorem remove (s : Finset ι) (a : ι → ℝ) {i : ι} (hi : i ∈ s) :
    mean (s.erase i) a = ((∑ j ∈ s, a j) - a i)/(s.card-1:ℝ) := by
  have p : 1 ≤ s.card := card_pos.mpr ⟨i,hi⟩
  unfold mean
  rw [card_erase_of_mem hi, Nat.cast_sub p,Nat.cast_one,sum_erase_eq_sub hi]

theorem averages (s : Finset ι) (a : ι → ℝ) (hn : 2 ≤ s.card) :
    ∑ i ∈ s, arith (s.erase i) a = s.card * arith s a := by
  have hn' : (2:ℝ) ≤ s.card := by exact_mod_cast hn
  have p : (s.card:ℝ)-1 ≠ 0 := by linarith
  unfold arith
  rw [scale s _ (by omega)]
  rw [sum_congr rfl (show ∀ i ∈ s, mean (s.erase i) (fun j => exp (a j)) =
    ((∑ j ∈ s, exp (a j)) - exp (a i))/(s.card-1:ℝ) from fun i hi => remove _ _ hi)]
  rw [← sum_div, sum_sub_distrib, sum_const, nsmul_eq_mul,div_eq_iff p]
  ring

theorem omitted (s : Finset ι) (a : ι → ℝ) (hn : 2 ≤ s.card) :
    (s.card-1:ℝ)*(∑ i ∈ s, geo (s.erase i) a) ≤
      s.card * (arith s a + (s.card-2:ℝ)*geo s a) := by
  have hn' : (2:ℝ) ≤ s.card := by exact_mod_cast hn
  have p : (s.card:ℝ)-1 ≠ 0 := by linarith
  have sf := scale s a (by omega)
  have center : ∑ i ∈ s, (a i-mean s a) = 0 := by
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sf,sub_self]
  have b := centered s (fun i => a i-mean s a) (s.card-1) (by linarith) (by linarith) center
  have z : geo s a * (∑ i ∈ s, exp (-(a i-mean s a)/(s.card-1:ℝ))) =
      ∑ i ∈ s, geo (s.erase i) a := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    unfold geo
    rw [← exp_add,remove _ _ hi,← sf]
    congr 1
    field_simp
    ring
  have u : geo s a * (∑ i ∈ s, exp (a i-mean s a)) = s.card * arith s a := by
    unfold geo arith
    rw [scale s _ (by omega),mul_sum]
    apply sum_congr rfl
    intro i _
    rw [← exp_add,add_sub_cancel]
  rw [← z]
  have b' := mul_le_mul_of_nonneg_left b (show 0 ≤ geo s a from (exp_pos _).le)
  nlinarith only [u,b']


def chord (s : Finset ι) (a : ι → ℝ) (k : ℕ) :=
  (((s.card:ℝ)-k)*arith s a + ((k:ℝ)-1)*geo s a)/(s.card-1:ℝ)

theorem contract (s : Finset ι) (a : ι → ℝ) (k : ℕ) (hk : 1 ≤ k)
    (h : 3 ≤ s.card) : ∑ i ∈ s, chord (s.erase i) a k ≤ s.card * chord s a k := by
  have hr : (3:ℝ) ≤ s.card := by exact_mod_cast h
  have kr : (1:ℝ) ≤ k := by exact_mod_cast hk
  have he (i : ι) (hi : i ∈ s) : chord (s.erase i) a k =
      (((s.card:ℝ)-1-k)*arith (s.erase i) a+((k:ℝ)-1)*geo (s.erase i) a)/(s.card-2:ℝ) := by
    unfold chord
    rw [card_erase_of_mem hi,Nat.cast_sub (show 1 ≤ s.card by omega),Nat.cast_one]
    ring
  rw [sum_congr rfl he,←sum_div,sum_add_distrib,←mul_sum,←mul_sum,averages _ _ (by omega)]
  unfold chord
  have e := mul_le_mul_of_nonneg_left (omitted s a (by omega)) (sub_nonneg.mpr kr)
  rw [div_le_iff₀ (by linarith), ← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (by linarith)]
  linarith only [e]

theorem recount (s : Finset ι) (f : Finset ι → ℝ) (k : ℕ) :
    (∑ i ∈ s, ∑ t ∈ powersetCard k (s.erase i), f t) =
      ((s.card-k:ℕ):ℝ)*(∑ t ∈ powersetCard k s, f t) := by
  have he (i : ι) : powersetCard k (s.erase i) = (powersetCard k s).filter (fun t => i ∉ t) := by
    ext t
    simp only [mem_filter,mem_powersetCard,subset_erase]
    tauto
  simp_rw [he,sum_filter]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨hs,hk⟩ := mem_powersetCard.mp ht
  have u : s.filter (fun i => i ∉ t) = s \ t := by ext; simp
  rw [←sum_filter,u,sum_const,nsmul_eq_mul,card_sdiff_of_subset hs,hk]

/-- The degree-k elementary symmetric sum of the kth roots is bounded by
a sharp interpolation between the arithmetic and geometric means. -/
theorem bound (s : Finset ι) (a : ι → ℝ) (k : ℕ) (hk : 1 ≤ k)
    (hn : 2 ≤ s.card) (hs : k ≤ s.card) :
    (∑ t ∈ powersetCard k s, geo t a) ≤ (s.card.choose k:ℝ) * chord s a k := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have hr : (2:ℝ) ≤ s.card := by exact_mod_cast hn
    have p : (s.card:ℝ)-1 ≠ 0 := by linarith
    by_cases e : k=s.card
    · subst k
      simp [powersetCard_self,chord,p]
    have lt : k < s.card := by omega
    by_cases first : k=1
    · subst k
      have val : ∑ t ∈ powersetCard 1 s, geo t a = ∑ i ∈ s, exp (a i) := by
        rw [powersetCard_one,sum_map]
        simp [geo,mean]
      rw [val,Nat.choose_one_right]
      have : chord s a 1 = arith s a := by simp [chord,p]
      rw [this,arith,scale _ _ (by omega)]
    have lt' : 3 ≤ s.card := by omega
    have c : (s.card-1:ℕ).choose k * (s.card:ℝ) =
        ((s.card-k:ℕ):ℝ)*(s.card.choose k:ℝ) := by
      have u := recount s (fun _ => 1) k
      simp only [sum_const,card_powersetCard,nsmul_eq_mul,mul_one] at u
      have v (i : ι) (hi : i ∈ s) :
          (((s.erase i).card.choose k):ℝ) = ((s.card-1:ℕ).choose k:ℝ) := by
        rw [card_erase_of_mem hi]
      rw [sum_congr rfl v,sum_const,nsmul_eq_mul,mul_comm] at u
      exact u
    apply le_of_mul_le_mul_left _ (show 0 < ((s.card-k:ℕ):ℝ) by exact_mod_cast Nat.sub_pos_of_lt lt)
    rw [← recount s (fun t => geo t a),← mul_assoc,← c,mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left (contract s a k hk lt') (by positivity))
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have card := card_erase_of_mem hi
    rw [←card]
    exact ih _ (erase_ssubset hi) (by omega) (by omega)

end SubsetMeans
