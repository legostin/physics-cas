module

public import PhysicsCAS.Power
public import Mathlib.RingTheory.Polynomial.Chebyshev

/-! Passive interfaces and a finite, two-radius phase retrieval theorem. -/
@[expose] public section
noncomputable section
namespace Scatter
open Polynomial

/-- A real interface with a complex return wave a+i b. -/
theorem interface (r a b : ℝ) :
    (1+r*a)^2 + (r*b)^2 - ((r+a)^2 + b^2) = (1-r^2)*(1-(a^2+b^2)) := by
  ring

/-- A span of one-pass intensity transmission s, including the return path. -/
theorem balance {s c r t l y : ℝ} (rest : r+t+l=1) (face : 1-y=c*(1-s^2*r)) :
    y + c*s*t + (c*(1-s)*(1+s*r)+c*s*l) = 1 := by
  linear_combination c*s*rest - face

theorem strip (r a b t : ℝ) :
    (r*b+t*a)-r*(b+r*t*a) = (1-r^2)*t*a ∧
    (b+r*t*a)-r*(r*b+t*a) = (1-r^2)*b := by
  constructor <;> ring

/-- Lag n-j, with the common radius factor removed. -/
def lag (n : ℕ) (a : ℕ → ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (j+1), (a i*a (n-(j-i)))*t^i

/-- Two autocorrelations recover all coefficients up to one sign.
The second weight t is the square of the smaller radius. -/
theorem recover {n : ℕ} {a b : ℕ → ℝ} {t : ℝ} (ht : 0 < t) (hu : t < 1)
    (ha : a 0 ≠ 0) (hn : a n ≠ 0)
    (one : ∀ j ≤ n, lag n a j 1 = lag n b j 1)
    (two : ∀ j ≤ n, lag n a j t = lag n b j t) :
    (∀ j ≤ n, a j = b j) ∨ (∀ j ≤ n, a j = -b j) := by
  have start : a 0*a n = b 0*b n := by simpa [lag] using one 0 (Nat.zero_le _)
  have hb : b 0 ≠ 0 := left_ne_zero_of_mul (start ▸ mul_ne_zero ha hn : b 0*b n ≠ 0)
  have edge (j : ℕ) (hj : j ≤ n) :
      a j*b 0 = b j*a 0 ∧ a 0*a (n-j) = b 0*b (n-j) := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      by_cases hz : j = 0
      · subst j
        exact ⟨mul_comm _ _, by simpa using start⟩
      let diff := fun i => a i*a (n-(j-i))-b i*b (n-(j-i))
      have ends (s : ℝ) (h : lag n a j s = lag n b j s) :
          diff 0 + diff j * s^j = 0 := by
        have f : (∑ i ∈ Finset.range (j+1), diff i*s^i) = 0 := by
          simpa only [diff,sub_mul,Finset.sum_sub_distrib,lag] using sub_eq_zero.mpr h
        rw [Finset.sum_range_succ, Finset.sum_eq_single_of_mem 0
          (Finset.mem_range.mpr (Nat.pos_of_ne_zero hz))] at f
        · simpa using f
        · intro i hi he
          have hlt := Finset.mem_range.mp hi
          have hj' := Nat.sub_lt (Nat.pos_of_ne_zero hz) (Nat.pos_of_ne_zero he)
          have p := (ih i hlt (hlt.le.trans hj)).1
          have q := (ih (j-i) hj' (hj'.le.trans hj)).2
          suffices diff i = 0 by rw [this, zero_mul]
          apply mul_right_cancel₀ hb
          dsimp [diff]
          linear_combination a (n-(j-i))*p + b i*q
      have f := ends 1 (one j hj)
      rw [one_pow,mul_one] at f
      have h : diff j = 0 := by
        apply mul_right_cancel₀ (sub_ne_zero.mpr (pow_lt_one₀ ht.le hu hz).ne)
        linear_combination ends t (two j hj) - f
      have h₀ : diff 0 = 0 := by rw [h,add_zero] at f; exact f
      simp only [diff, Nat.sub_self, Nat.sub_zero, sub_eq_zero] at h h₀
      refine ⟨?_,h₀⟩
      apply mul_right_cancel₀ hn
      linear_combination b 0*h - b j*start
  have sign : a 0^2 = b 0^2 := by
    simpa [pow_two] using (edge n le_rfl).2
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp sign with s|s
  · left
    intro j hj
    exact mul_right_cancel₀ hb (by rw [(edge j hj).1,s])
  · right
    intro j hj
    exact mul_right_cancel₀ hb (by rw [(edge j hj).1,s,mul_neg,neg_mul])

def series (f : ℕ → ℝ) (m : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range m, C (f k) * Chebyshev.T ℝ (k : ℤ)

theorem shorter (f : ℕ → ℝ) (m : ℕ) : (series f m).degree < (m : WithBot ℕ) := by
  induction m with
  | zero => simp [series]
  | succ m ih =>
    unfold series at *
    rw [Finset.sum_range_succ]
    apply lt_of_le_of_lt (degree_add_le _ _)
    have h : (m : WithBot ℕ) < ((m+1 : ℕ) : WithBot ℕ) :=
      WithBot.coe_lt_coe.mpr (Nat.lt_succ_self m)
    apply max_lt (ih.trans h)
    by_cases hf : f m = 0
    · simp [hf]
    rw [degree_C_mul hf, Chebyshev.degree_T]
    exact h

theorem independent {f : ℕ → ℝ} {m : ℕ} (h : series f m = 0) :
    ∀ i < m, f i = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    unfold series at h
    rw [Finset.sum_range_succ] at h
    have last : f m = 0 := by
      by_contra he
      have below := shorter f m
      unfold series at below
      rw [eq_neg_of_add_eq_zero_left h, degree_neg, degree_C_mul he, Chebyshev.degree_T] at below
      exact lt_irrefl (m : WithBot ℕ) below
    simp only [last,map_zero,zero_mul,add_zero] at h
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with a|a
    · exact ih h i a
    · exact a ▸ last

theorem interpolate {m : ℕ} (f : ℕ → ℝ) {xs : Fin m → ℝ} (hx : Function.Injective xs)
    (h : ∀ i, (series f m).eval (xs i) = 0) : ∀ k < m, f k = 0 := by
  apply independent
  by_contra he
  apply he
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx h
  rw [Fintype.card_fin]
  exact (natDegree_lt_iff_degree_lt he).mpr (shorter f m)

def weight (n : ℕ) (a : ℕ → ℝ) (r : ℝ) (k : ℕ) : ℝ :=
  (if k=0 then 1 else 2) * r^k * lag n a (n-k) (r^2)

def power (n : ℕ) (a : ℕ → ℝ) (r : ℝ) (x : ℝ) :=
  (series (weight n a r) (n+1)).eval x

/-- n+1 unit-circle samples and n samples at a smaller positive radius suffice
for a degree n real polynomial in the Chebyshev intensity representation. -/
theorem twoRadii {n : ℕ} {a b : ℕ → ℝ} {r : ℝ} (hr : 0 < r) (hu : r < 1)
    (ha : a 0 ≠ 0) (hn : a n ≠ 0)
    {xs : Fin (n+1) → ℝ} {ys : Fin n → ℝ}
    (hx : Function.Injective xs) (hy : Function.Injective ys)
    (outer : ∀ i, power n a 1 (xs i) = power n b 1 (xs i))
    (inner : ∀ i, power n a r (ys i) = power n b r (ys i)) :
    (∀ j ≤ n, a j = b j) ∨ (∀ j ≤ n, a j = -b j) := by
  let f := fun s k => weight n a s k - weight n b s k
  have identity (s x : ℝ) :
      (series (f s) (n+1)).eval x = power n a s x - power n b s x := by
    simp only [series,power,f,map_sub,sub_mul,Finset.sum_sub_distrib,eval_sub]
  have step (s : ℝ) (hs : 0 < s) (j : ℕ) (hj : j ≤ n) (h : f s (n-j) = 0) :
      lag n a j (s^2) = lag n b j (s^2) := by
    have pos : (0:ℝ) < (if n-j=0 then 1 else 2) * s^(n-j) := by
      split <;> positivity
    unfold f weight at h
    rw [Nat.sub_sub_self hj, ← mul_sub] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left pos.ne')
  have p := interpolate (f 1) hx (fun i => by rw [identity, outer, sub_self])
  have one (j : ℕ) (hj : j ≤ n) : lag n a j 1 = lag n b j 1 := by
    simpa only [one_pow] using step 1 one_pos j hj
      (p _ (Nat.lt_succ_of_le (Nat.sub_le n j)))
  have lead : f r n = 0 := by
    have e : a 0*a n = b 0*b n := by simpa [lag] using one 0 (Nat.zero_le _)
    simp [f,weight,lag,e]
  have q := interpolate (f r) hy (fun i => by
    have e := identity r (ys i)
    rw [inner,sub_self] at e
    unfold series at e
    rw [Finset.sum_range_succ,lead,map_zero,zero_mul,add_zero] at e
    exact e)
  apply recover (sq_pos_of_pos hr) (pow_lt_one₀ hr.le hu (by decide : 2 ≠ 0)) ha hn one
  intro j hj
  apply step r hr j hj
  rcases (Nat.sub_le n j).eq_or_lt with h|h
  · rw [h,lead]
  · exact q _ h

/-- Coefficients from the diagonal metric density and one inverse metric entry. -/
theorem metric {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    (a*b*c*d)/(a^2*c^2) = (d/c)/(a/b) ∧
    (a*b*c*d)/(b^2*c^2) = (d/c)*(a/b) ∧
    (d/c)*(c/d) = 1 := by
  refine ⟨?_,?_,?_⟩ <;> field_simp

/-- Transmission follows from continuity of the time derivative and the flux. -/
theorem boundary {l r y z : ℝ} (hl : 0 < l) (hr : 0 < r)
    (f : 1+y=z) (g : l*(1-y)=r*z) : y=(l-r)/(l+r) := by
  apply (eq_div_iff (by positivity : l+r ≠ 0)).mpr
  linear_combination (r)*f - g

theorem dual {l r : ℝ} (hl : 0 < l) (hr : 0 < r) :
    (1/l-1/r)/(1/l+1/r) = -((l-r)/(l+r)) := by
  field_simp
  ring

theorem window {a d l h e y : ℝ} (hd : 0 < d) (hl : 0 ≤ a-l*d)
    (hh : 0 ≤ h*d-a) (hy : |y-a/d| ≤ e) :
    l-e ≤ y ∧ y ≤ h+e := by
  have l₀ := (le_div_iff₀ hd).mpr (sub_nonneg.mp hl)
  have h₀ := (div_le_iff₀ hd).mpr (sub_nonneg.mp hh)
  obtain ⟨r, s⟩ := abs_le.mp hy
  constructor
  · linear_combination l₀ + r
  · linear_combination h₀ + s

end Scatter
