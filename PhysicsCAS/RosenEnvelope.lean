module

public import PhysicsCAS.RosenField
public import PhysicsCAS.RosenTransfer
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Turn a certificate for a polynomial in sin² into an exact feasibility
threshold. At equality the electric field changes sign at a double zero
of its square. Taking the unsigned square root would create a cusp. -/
@[expose] public section
noncomputable section
namespace Rosen
open Real Set Axis
set_option maxHeartbeats 2100000

def clock (n : ℕ) (s : ℝ) := sin (n*s)^2
def profile (p : ℝ → ℝ) (n : ℕ) := repeatAt (phase p) n
def slope (d : ℝ → ℝ) (n : ℕ) (s : ℝ) := n*repeatAt (speed d) n s

structure Envelope (p d q : ℝ → ℝ) (c M : ℝ) : Prop where
  zero : p 0=0
  first : ∀ x, HasDerivAt p (d x) x
  second : Differentiable ℝ d
  smooth : Differentiable ℝ q
  peak : c ∈ Icc 0 1
  factor : ∀ x, M-strain d x=(c-x)^2*q x
  positive : ∀ x ∈ Icc (0:ℝ) 1, 0<q x

theorem unit (n : ℕ) (s : ℝ) : clock n s ∈ Icc 0 1 :=
  ⟨sq_nonneg _,by unfold clock; linarith [sin_sq_add_cos_sq (n*s),sq_nonneg (cos (n*s))]⟩

theorem hits {c : ℝ} (hc : c ∈ Icc 0 1) {n : ℕ} (hn : 0<n) :
    ∃ t ∈ Icc (0:ℝ) π, clock n t=c := by
  have lo := sqrt_nonneg c
  have hi : √c ≤ 1 := by simpa using sqrt_le_sqrt hc.2
  have t := arcsin_nonneg.mpr lo
  have b : 0<(n:ℝ) := by positivity
  have m : 1≤(n:ℝ) := by exact_mod_cast hn
  refine ⟨arcsin (√c)/n,⟨div_nonneg t b.le,?_⟩,?_⟩
  · rw [div_le_iff₀ b]
    linarith [mul_le_mul_of_nonneg_left m pi_pos.le,arcsin_le_pi_div_two (√c),pi_pos]
  · rw [clock,mul_div_cancel₀ _ b.ne',sin_arcsin (by linarith) hi,sq_sqrt hc.1]

theorem scalar (d : ℝ → ℝ) (n : ℕ) (s : ℝ) :
    slope d n s ^ 2 = (n:ℝ)^2*strain d (clock n s) := by
  unfold slope repeatAt clock
  rw [mul_pow,squareSpeed]

variable {p d q : ℝ → ℝ} {c M : ℝ} {n : ℕ}

theorem Envelope.lower (h : Envelope p d q c M) (x : ℝ) (hx : x ∈ Icc 0 1) :
    strain d x ≤ M := by
  have := h.positive x hx
  exact sub_nonneg.mp ((h.factor x).symm ▸ (mul_nonneg (sq_nonneg _) this.le) :
    0≤M-strain d x)

theorem threshold (h : Envelope p d q c M) (hn : 0<n) :
    (∃ e : ℝ → ℝ, Solution (profile p n) (slope d n) e) ↔ (n:ℝ)^2*M≤1 := by
  constructor
  · rintro ⟨e,r⟩
    obtain ⟨t,_,ht⟩ := hits h.peak hn
    have u := necessary r t
    have v : strain d c=M := by
      exact (sub_eq_zero.mp (by simpa only [sub_self,zero_pow (by decide : 2≠0),zero_mul] using h.factor c : M-strain d c=0)).symm
    rw [scalar,ht,v] at u
    linarith [sq_nonneg (e t)]
  intro b
  have t : Differentiable ℝ (slope d n) := by
    have := h.second
    unfold slope repeatAt speed
    fun_prop
  rcases b.eq_or_lt with eq|lt
  · let e := fun s => n*(c-clock n s)*√(q (clock n s))
    have u : Differentiable ℝ (clock n) := by unfold clock; fun_prop
    have v := (h.smooth.comp u).sqrt (fun s => (h.positive _ (unit n s)).ne')
    refine ⟨e,solve (repeatSpeed h.first n) t
      ((differentiable_const _ |>.mul (differentiable_const _ |>.sub u)).mul v) ?_⟩
    intro s
    unfold e
    rw [mul_pow,sq_sqrt (h.positive _ (unit n s)).le,scalar]
    linear_combination eq - (n:ℝ)^2*h.factor (clock n s)
  · have w (s) : 0<1-slope d n s^2 := by
      rw [scalar]
      exact sub_pos.mpr ((mul_le_mul_of_nonneg_left (h.lower _ (unit n s))
        (sq_nonneg (n:ℝ))).trans_lt lt)
    have u : Differentiable ℝ (fun s => 1-slope d n s^2) := by fun_prop
    exact ⟨_,solve (repeatSpeed h.first n) t (u.sqrt (fun s => (w s).ne'))
      (fun s => sq_sqrt (w s).le)⟩

theorem fixedEnds (h : Envelope p d q c M) (n : ℕ) :
    profile p n 0=0 ∧ profile p n π=0 ∧ slope d n 0=0 ∧ slope d n π=0 := by
  simp [profile,slope,repeatAt,phase,speed,h.zero,sin_nat_mul_pi]

theorem same (h : Envelope p d q c M) (hn : 0<n) (r : Launch) :
    data area (profile p n) r π=data area (phase p) r π := by
  have a : Continuous p := continuous_iff_continuousAt.mpr fun x => (h.first x).continuousAt
  exact transfer (by unfold phase; fun_prop) (repeated p) hn area r

end Rosen
