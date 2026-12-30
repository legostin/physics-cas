module

public import PhysicsCAS.Sumrule
public import Mathlib.Analysis.Convex.Mul

/-! A photon response test for a continuum of compactification scales. -/
@[expose] public section
noncomputable section
namespace Opacity
open Finset Real Set
set_option maxHeartbeats 2000000

/-- The off-diagonal part of a complex Hermitian trace pairing may be
    flattened to its real and imaginary coordinates. The squared norms
    of the two blocks are bounded together. -/
theorem centered {I J : Type*} [Fintype I] [Fintype J]
    {a d : I → ℝ} {u v : J → ℝ} {t R Z : ℝ}
    (ht : 0 ≤ t) (hd : ∀ i, 0 ≤ d i)
    (tr : ∑ i, d i ≤ R)
    (contraction : (∑ i, d i ^ 2) + ∑ j, v j ^ 2 ≤ R)
    (noise : (∑ i, (max 0 (a i - t)) ^ 2) + ∑ j, u j ^ 2 ≤ Z) :
    (∑ i, a i*d i) + ∑ j, u j*v j ≤ t*R + √(Z*R) := by
  let p : I ⊕ J → ℝ := Sum.elim (fun i => max 0 (a i - t)) u
  let q : I ⊕ J → ℝ := Sum.elim d v
  have hp : ∑ k, p k ^ 2 ≤ Z := by
    simpa [p, Fintype.sum_sum_type] using noise
  have hq : ∑ k, q k ^ 2 ≤ R := by
    simpa [q, Fintype.sum_sum_type] using contraction
  have hz := le_trans (sum_nonneg fun _ _ => sq_nonneg _) hp
  have h := le_sqrt_of_sq_le ((sum_mul_sq_le_sq_mul_sq univ p q).trans
    (mul_le_mul hp hq (sum_nonneg fun _ _ => sq_nonneg _) hz))
  simp only [Fintype.sum_sum_type, p, q, Sum.elim_inl, Sum.elim_inr] at h
  have e : (∑ i, (a i-t)*d i) ≤ ∑ i, max 0 (a i-t)*d i :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (le_max_right _ _) (hd i)
  simp only [sub_mul, sum_sub_distrib, ← mul_sum] at e
  linarith [mul_le_mul_of_nonneg_left tr ht]

/-- Weighted first moment with all mass squares normalized to gravity. -/
theorem response {I : Type*} [Fintype I] {w m r : I → ℝ}
    {e y A B x : ℝ} (hy : 4*y ≤ e) (hw : ∀ i, 0 ≤ w i)
    (pair : ∀ i, e - 4*m i ≤ e*r i)
    (norm : A ≤ ∑ i, w i)
    (cost : ∑ i, (m i-y)*w i ≤ B*x^2) :
    (e-4*y)*A - 4*B*x^2 ≤ e*∑ i, r i*w i := by
  have h : (∑ i, ((e-4*y)*w i - 4*((m i-y)*w i))) ≤ ∑ i, e*(r i*w i) :=
    sum_le_sum fun i _ => by nlinarith [mul_le_mul_of_nonneg_right (pair i) (hw i)]
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum] at h
  linarith [mul_le_mul_of_nonneg_left norm (sub_nonneg.mpr hy)]

/-- A bound on y*x^n and endpoint bounds control every interior point. -/
theorem curve (n : ℕ) {a b x y l h c A B g : ℝ}
    (ha : 0 < a) (hx : x ∈ Icc a b) (hc : 0 ≤ c)
    (hy : y*x^n ≤ c) (hl : c ≤ l*a^n) (hh : c ≤ h*b^n)
    (p : 0 ≤ A) (q : 0 ≤ B)
    (left : A*l+B*a^2 < g) (right : A*h+B*b^2 < g) :
    A*y+B*x^2 < g := by
  have hab := hx.1.trans hx.2
  have hx' := ha.trans_le hx.1
  have hb := ha.trans_le hab
  have seg : x ∈ segment ℝ a b := by rwa [segment_eq_Icc hab]
  have u := (convexOn_zpow (𝕜 := ℝ) (-(n : ℤ))).smul (mul_nonneg p hc)
  have v := (convexOn_zpow (𝕜 := ℝ) 2).smul q
  have d := (u.add v).le_on_segment ha hb seg
  simp only [Pi.add_apply, smul_eq_mul, zpow_neg, zpow_natCast,
    show (2:ℤ) = ((2:ℕ):ℤ) from rfl, ← div_eq_mul_inv, mul_div_assoc] at d
  have low := (le_div_iff₀ (pow_pos hx' n)).2 hy
  have first := (div_le_iff₀ (pow_pos ha n)).2 hl
  have last := (div_le_iff₀ (pow_pos hb n)).2 hh
  exact lt_of_le_of_lt ((add_le_add_left (mul_le_mul_of_nonneg_left low p) _).trans d)
    (max_lt (lt_of_le_of_lt (add_le_add_left (mul_le_mul_of_nonneg_left first p) _) left)
      (lt_of_le_of_lt (add_le_add_left (mul_le_mul_of_nonneg_left last p) _) right))

structure Trial where
  active : ℚ
  kinetic : ℚ
  support : ℚ
  center : ℚ
  variance : ℚ
  bound : ℚ

/-- Consequence of the two trace inequalities if direct exchange is capped.
    Here e is the squared energy divided by the squared gravity scale. -/
def Trial.response (w : Trial) (x y e R : ℝ) : Prop :=
  4*y < e → w.support*x^2 ≤ e →
    (e-4*y)*w.active - 4*w.kinetic*x^2 ≤
      e*(w.center*R + √(w.variance*R))

abbrev Trial.valid (w : Trial) (T : ℚ) :=
  0 < w.active ∧ 0 ≤ w.kinetic ∧ 0 ≤ w.support ∧
  0 ≤ w.center ∧ 0 ≤ w.variance ∧ w.center*T ≤ w.bound ∧
  w.variance*T ≤ (w.bound-w.center*T)^2 ∧ w.bound < w.active

theorem Trial.excess {w : Trial} {x y e R : ℝ} {T : ℚ}
    (t : 0 ≤ T) (v : w.valid T) (h : w.response x y e R) (_hr : 0 ≤ R)
    (he : 0 < e) (hs : w.support*x^2 ≤ e)
    (high : 4*w.active*y + 4*w.kinetic*x^2 < e*((w.active:ℝ)-w.bound)) :
    (T : ℝ) < R := by
  obtain ⟨a,b,_,d,f,g,k,_⟩ := v
  have a' : 0 < (w.active:ℝ) := by exact_mod_cast a
  have d' : 0 ≤ (w.center:ℝ) := by exact_mod_cast d
  have b' : 0 ≤ (w.kinetic:ℝ) := by exact_mod_cast b
  have f' : 0 ≤ (w.variance:ℝ) := by exact_mod_cast f
  have g' : (w.center:ℝ)*T ≤ w.bound := by exact_mod_cast g
  have k' : (w.variance:ℝ)*T ≤ ((w.bound:ℝ)-w.center*T)^2 := by exact_mod_cast k
  have m : 0 ≤ (w.bound:ℝ) := le_trans (mul_nonneg d' (by exact_mod_cast t)) g'
  have hy : 4*y < e := by
    apply lt_of_mul_lt_mul_right _ a'.le
    nlinarith [mul_nonneg he.le m, mul_nonneg b' (sq_nonneg x)]
  by_contra! lt
  have s := sqrt_le_iff.mpr ⟨sub_nonneg.mpr g',
    le_trans (mul_le_mul_of_nonneg_left lt f') k'⟩
  have z : w.center*R + √(w.variance*R) ≤ w.bound := by
    linarith [mul_le_mul_of_nonneg_left lt d']
  linarith [h hy hs, mul_le_mul_of_nonneg_left z he.le]

structure Piece where
  lo : ℚ
  hi : ℚ
  low : ℚ
  high : ℚ
  trial : Trial

abbrev Piece.valid (p : Piece) (n : ℕ) (c e T : ℚ) :=
  0 < p.lo ∧ p.lo ≤ p.hi ∧ p.trial.valid T ∧
  c ≤ p.low * p.lo^n ∧ c ≤ p.high * p.hi^n ∧
  p.trial.support*p.hi^2 ≤ e ∧
  4*p.trial.active*p.low + 4*p.trial.kinetic*p.lo^2 < e*(p.trial.active-p.trial.bound) ∧
  4*p.trial.active*p.high + 4*p.trial.kinetic*p.hi^2 < e*(p.trial.active-p.trial.bound)

theorem Piece.excess {p : Piece} {n : ℕ} {c e T : ℚ} {x u y E R : ℝ}
    (hc : 0 ≤ c) (he : 0 < e) (ht : 0 ≤ T)
    (v : p.valid n c e T) (h : p.trial.response x y E R)
    (hx : 0 ≤ x) (xu : x ≤ u) (seg : u ∈ Icc (p.lo:ℝ) p.hi)
    (hy : y*u^n ≤ c) (hr : 0 ≤ R) (en : (e:ℝ) ≤ E) :
    (T:ℝ) < R := by
  obtain ⟨ha,_,valid,hl,hh,hs,h1,h2⟩ := v
  let w := p.trial
  have hw : 0 ≤ (w.support:ℝ) := by exact_mod_cast valid.2.2.1
  have hk : 0 ≤ (w.kinetic:ℝ) := by exact_mod_cast valid.2.1
  have am : 0 < (w.active:ℝ) := by exact_mod_cast valid.1
  have ht' : (w.bound:ℝ) < w.active := by exact_mod_cast valid.2.2.2.2.2.2.2
  refine Trial.excess ht valid h hr (lt_of_lt_of_le (by exact_mod_cast he) en) ?_ ?_
  · exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx (xu.trans seg.2) 2) hw).trans
      (le_trans (by exact_mod_cast hs) en)
  · have k : 4*(w.active:ℝ)*y+4*w.kinetic*u^2 < (e:ℝ)*((w.active:ℝ)-w.bound) := by
      apply curve n (l := (p.low:ℝ)) (h := (p.high:ℝ)) (by exact_mod_cast ha) seg
        (by exact_mod_cast hc) hy (by exact_mod_cast hl) (by exact_mod_cast hh)
        (by positivity) (by positivity) (by exact_mod_cast h1) (by exact_mod_cast h2)
    exact lt_of_le_of_lt
      (add_le_add_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx xu 2)
        (by positivity : 0 ≤ 4*(w.kinetic:ℝ))) _)
      (lt_of_lt_of_le k (mul_le_mul_of_nonneg_right en (sub_nonneg.mpr ht'.le)))

def chain (n : ℕ) (u c e T : ℚ) : ℚ → List Piece → Bool
  | a, [] => decide (a = u)
  | a, p::ps => decide (a = p.lo ∧ p.valid n c e T) && chain n u c e T p.hi ps

theorem selectPiece {n : ℕ} {a b c e T : ℚ} (ps : List Piece)
    (ok : chain n b c e T a ps = true) (nz : ps ≠ []) {v : ℝ}
    (lo : (a:ℝ) ≤ v) (hi : v ≤ b) :
    ∃ p ∈ ps, p.valid n c e T ∧ v ∈ Icc (p.lo:ℝ) p.hi := by
  induction ps generalizing a with
  | nil => exact False.elim (nz rfl)
  | cons p ps ih =>
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq] at ok
    rcases ok with ⟨⟨rfl,valid⟩,rest⟩
    by_cases h : v ≤ p.hi
    · exact ⟨p, List.mem_cons_self, valid, lo, h⟩
    have psnz : ps ≠ [] := by
      intro hn
      rw [hn] at rest
      simp only [chain, decide_eq_true_eq] at rest
      exact h (rest.symm ▸ hi)
    obtain ⟨q,hq,val,seg⟩ := ih rest psnz (le_of_not_ge h)
    exact ⟨q, List.mem_cons_of_mem p hq, val, seg⟩

/-- Check every real x in a closed range. The first point also covers x
    below the knee when the cap on y there is valid. -/
def Covers (n : ℕ) (l u c e T : ℚ) (ps : List Piece) : Prop :=
  ∀ x y E R : ℝ, 0 ≤ x → x ≤ u → y*(max x (l:ℝ))^n ≤ c →
    (e:ℝ) ≤ E → 0 ≤ R → (∀ p ∈ ps, p.trial.response x y E R) → (T:ℝ) < R

theorem certified {n : ℕ} {l u c e T : ℚ} {ps : List Piece}
    (nz : ps ≠ []) (fixed : 0 ≤ c ∧ 0 < e ∧ 0 ≤ T ∧ l ≤ u)
    (ok : chain n u c e T l ps = true) : Covers n l u c e T ps := by
  intro x y E R hx hu hy en hr h
  have hi : max x (l:ℝ) ≤ u := max_le hu (by exact_mod_cast fixed.2.2.2)
  obtain ⟨p,hp,hv,seg⟩ := selectPiece ps ok nz (le_max_right x l) hi
  exact Piece.excess fixed.1 fixed.2.1 fixed.2.2.1 hv (h p hp) hx (le_max_left _ _) seg hy hr en

/-- A decreasing power bound past the knee can be joined to any
    global cap below it, including the degenerate one-point case. -/
theorem project {n : ℕ} {x y l u b : ℝ} (hu : x ≤ u)
    (small : x ≤ l → y ≤ b) (hl : 0 ≤ l)
    (large : l < u → y*x^n ≤ b*l^n) :
    y*(max x l)^n ≤ b*l^n := by
  rcases le_or_gt x l with h | h
  · rw [max_eq_right h]
    exact mul_le_mul_of_nonneg_right (small h) (pow_nonneg hl _)
  rw [max_eq_left h.le]
  exact large (h.trans_le hu)

/-- Reduce the torus volume law without extracting irrational roots. -/
theorem volume (n : ℕ) {x y A M m G : ℝ}
    (hx : x*G=M) (hy : y*G^2=m^2)
    (h : A*M^n ≤ G^(n+2)) (hg : 0 < G) (hpos : 0 ≤ y) :
    A*x^(n+2) ≤ M^2 ∧ A*y*x^n ≤ m^2 := by
  have h' : A*x^n ≤ G^2 := by
    apply le_of_mul_le_mul_right _ (pow_pos hg n)
    rw [mul_assoc, ← mul_pow, hx, mul_comm (G^2), ← pow_add]
    exact h
  constructor
  · rw [← hx, mul_pow, pow_add, ← mul_assoc, mul_comm (x^2) (G^2)]
    exact mul_le_mul_of_nonneg_right h' (sq_nonneg _)
  · rw [← hy, mul_comm A, mul_assoc]
    exact mul_le_mul_of_nonneg_left h' hpos

theorem absorption {R a inv target : ℝ} (ha : 0 < a)
    (hint : 1 ≤ a*inv) (ht : 0 ≤ target) (h : 3*inv*target < R) :
    target < a*R/3 := by
  nlinarith [mul_lt_mul_of_pos_left h ha, mul_le_mul_of_nonneg_right hint ht]

/-- Dirac response is monotone between threshold and the massless limit. -/
theorem monotone {v w : ℝ} (hv : 0 ≤ v) (vw : v ≤ w) (hw : w ≤ 1) :
    v*(3-v^2)/2 ≤ w*(3-w^2)/2 := by
  have a : 0 ≤ 3-w^2-w*v-v^2 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr vw) a]

end Opacity
