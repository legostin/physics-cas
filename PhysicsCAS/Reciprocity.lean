module

public import PhysicsCAS.Budget

/-! A reciprocal radial force and the observable part of a common quadratic response. -/
@[expose] public section
noncomputable section
namespace ReciprocityLaw

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Rows of m are the field gradients of the varying constants at the background. -/
def dot (x y : ι → ℝ) := ∑ i, x i * y i

def kick (m : κ → ι → ℝ) (q : κ → ℝ) (i : ι) := ∑ j, q j * m j i

def radial (x : ι → ℝ) (m : κ → ι → ℝ) (s d : κ → ℝ) :=
    dot (fun i => x i + kick m s i) (kick m d)

def signal (x : ι → ℝ) (m : κ → ι → ℝ) (i : κ) := dot x (m i)/2

def gram (m : κ → ι → ℝ) (i j : κ) := dot (m i) (m j)

def report (z : κ → ℝ) (C : κ → κ → ℝ) (s d : κ → ℝ) :=
    ∑ i, d i * (2*z i + ∑ j, C i j * s j)

theorem commute (x y : ι → ℝ) : dot x y = dot y x := by
  simp [dot,mul_comm]

theorem expansion (x : ι → ℝ) (m : κ → ι → ℝ) (d : κ → ℝ) :
    dot x (kick m d) = ∑ i, d i * dot x (m i) := by
  simp only [dot,kick,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem compile (x : ι → ℝ) (m : κ → ι → ℝ) (s d : κ → ℝ) :
    radial x m s d = report (signal x m) (gram m) s d := by
  rw [radial, expansion, report]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  have h : dot (fun j => x j + kick m s j) (m i) = dot x (m i) + dot (kick m s) (m i) := by
    simp only [dot,add_mul,Finset.sum_add_distrib]
  rw [h,commute (kick m s),expansion,signal]
  simp only [gram]
  rw [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

omit [Fintype κ] in
theorem symmetric (m : κ → ι → ℝ) (i j : κ) : gram m i j = gram m j i :=
  commute (m i) (m j)

/-- Linear averaging may destroy positivity but keeps reciprocity. -/
theorem transfer {C : κ → κ → ℝ} (sym : ∀ i j, C i j = C j i) (z s t : κ → ℝ) :
    report z C t s - report z C s t = 2 * ∑ i, (s i - t i)*z i := by
  have h : (∑ i, ∑ j, s i * (C i j * t j)) = ∑ i, ∑ j, t i * (C i j * s j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [sym j i]
    ring
  simp only [report,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  rw [h,add_sub_add_right_eq_sub,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem reciprocal (x : ι → ℝ) (m : κ → ι → ℝ) (s t : κ → ℝ) :
    radial x m t s - radial x m s t = 2 * ∑ i, (s i - t i)*signal x m i := by
  rw [compile,compile]
  exact transfer (symmetric m) _ _ _

def det (a b c d : ℝ) := a*d-b*c

def row (z w a b c s t u v : ℝ) := u*(2*z+a*s+b*t)+v*(2*w+b*s+c*t)

/-- Two test pairs suffice, even though neither test pair matches the sources. -/
theorem four (z w a b c s t S T u v U V : ℝ) :
    det s t U V * row z w a b c S T u v + det u v s t * row z w a b c S T U V -
    det S T U V * row z w a b c s t u v - det u v S T * row z w a b c s t U V =
    2 * det u v U V * ((s-S)*z+(t-T)*w) := by
  unfold det row
  ring

open MirrorLaw

def eligible (r s : Fin 3) (p q : Fin 4) : Prop :=
    slope p^2 = count p*track r ∧ slope q^2 = count q*track s ∧ slope p*slope q ≠ 0

instance (r s : Fin 3) (p q : Fin 4) : Decidable (eligible r s p q) := by
  unfold eligible
  infer_instance

theorem selected : ∀ (r s : Fin 3) (p q : Fin 4),
    eligible r s p q ↔ track r = 1 ∧ track s = 1 ∧ count p = 1 ∧ count q = 1 ∧
      (slope p*slope q = 1 ∨ slope p*slope q = -1) := by
  decide +kernel

theorem sidebands (x y a b : ℝ) :
    (x*Real.cos a)*(y*Real.cos b) =
      x*y/2*(Real.cos (a+b)+Real.cos (a-b)) := by
  rw [Real.cos_add, Real.cos_sub]
  ring

theorem directions {k w l c : ℝ} (kl : 5 ≤ k) (kh : k ≤ 7)
    (wl : 22/100 ≤ w) (wh : w ≤ 24/100)
    (hl : l = 1 ∨ l = -1) (hc : c = 1 ∨ c = -1) :
    let e := 1-w+w*l
    0 < e ∧ (5 ≤ k*c/e ∧ k*c/e ≤ 7 ∨ -7 ≤ k*c/e ∧ k*c/e ≤ -5 ∨
      125/14 ≤ k*c/e ∧ k*c/e ≤ 175/13 ∨ -(175/13) ≤ k*c/e ∧ k*c/e ≤ -(125/14)) := by
  rcases hl with rfl|rfl <;> rcases hc with rfl|rfl <;> dsimp only
  · rw [show 1-w+w*1 = 1 by ring, div_one, mul_one]
    exact ⟨zero_lt_one, Or.inl ⟨kl,kh⟩⟩
  · rw [show 1-w+w*1 = 1 by ring, div_one, mul_neg_one]
    exact ⟨zero_lt_one, Or.inr (Or.inl ⟨by linarith,by linarith⟩)⟩
  · have he : 0 < 1-w+w*(-1) := by linarith
    exact ⟨he, Or.inr (Or.inr (Or.inl
      ⟨(le_div_iff₀ he).mpr (by linarith), (div_le_iff₀ he).mpr (by linarith)⟩))⟩
  · have he : 0 < 1-w+w*(-1) := by linarith
    exact ⟨he, Or.inr (Or.inr (Or.inr
      ⟨(le_div_iff₀ he).mpr (by linarith), (div_le_iff₀ he).mpr (by linarith)⟩))⟩

/-- Keep backgrounds x,y on the first two coordinates. In each symmetric
    field matrix the visible off-diagonal entry is z or w. Two unexcited
    coordinates have couplings proportional to the remaining rows. -/
def extended (z w a b c s t u v x y : ℝ) :=
    (x+(s*z+t*w)*y)*((u*z+v*w)*y) +
    (y+(s*z+t*w)*x)*((u*z+v*w)*x) +
    (s*x+(s*a+t*b)*y/2)*(u*x+(u*a+v*b)*y/2) +
    (t*x+(s*b+t*c)*y/2)*(v*x+(u*b+v*c)*y/2)

/-- Any symmetric nuisance matrix in a mixed coefficient can occur in
    the unrestricted Hessian model. This says nothing about discrete wraps. -/
theorem realize (z w a b c s t u v x y : ℝ) :
    extended z w a b c s t u v x y - extended z w a b c s t u v x (-y) =
    2*x*y * row z w a b c s t u v := by
  unfold extended row
  ring

theorem contrast {k b v : ℝ} (hv : 0 < v) (h : 0 ≤ (k-b)*v) : b ≤ k :=
  sub_nonneg.mp (nonneg_of_mul_nonneg_left h hv)

theorem failure {a b k : ℝ} (ha : a ≤ k) (hb : b < a) : b < k :=
  hb.trans_le ha

open Filter Topology

/-- A strict improvement on all saturated rows suffices to lower the maximum
    over a finite design. The alternative need not fit any slack row. -/
theorem improve {a b : ι → ℝ} {m : ℝ} (hm : 0 < m) (bound : ∀ i, |a i| ≤ m)
    (fit : ∀ i, |a i| = m → b i = 0) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ i, |(1-t)*a i+t*b i| < m := by
  have step : ∀ i, ∀ᶠ t in 𝓝[>] (0:ℝ), |(1-t)*a i+t*b i| < m := by
    intro i
    rcases (bound i).eq_or_lt with h|h
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
          (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht hu
      have ht' : 0 < t := ht
      have hu' : t < 1 := hu
      rw [fit i h, mul_zero, add_zero, abs_mul, abs_of_pos (sub_pos.mpr hu'),h]
      linarith [mul_pos ht' hm]
    · have f : ContinuousAt (fun t : ℝ => |(1-t)*a i+t*b i|) 0 := by fun_prop
      exact (f.eventually (gt_mem_nhds (by simpa using h))).filter_mono nhdsWithin_le_nhds
  have e : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t < 1 ∧ ∀ i, |(1-t)*a i+t*b i| < m := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),eventually_all.mpr step] with t h j f
    exact ⟨h,j,f⟩
  exact e.exists

end ReciprocityLaw
