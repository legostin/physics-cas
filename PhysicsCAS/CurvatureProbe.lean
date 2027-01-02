module

public import PhysicsCAS.PolynomialProbe
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-! Sampling a pair that sweeps all directions far from any given centre.
This construction is existential. It gives no effective clock for finding a hit. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace CurvatureProbe
open PolynomialProbe Set Filter Polynomial
open scoped Topology

/-- A trigger fixes the first channel and makes the second positive and
arbitrarily large even after multiplication by squared remaining time. -/
def Trigger (f : ℝ → ℂ) (a : ℝ) :=
  ∀ c L b : ℝ, b<0 → ∃ t, t∈Ioo a 0 ∧ b<t ∧ (f t).re=c ∧
    L<(f t).im ∧ L<t^2*(f t).im

def turn (w : ℂ) (f : ℝ → ℂ) (t : ℝ) := w⁻¹*f t

/-- A weak form of winding. The phase test and the magnitude test must
hold at the very same point. -/
def Sweep (f : ℝ → ℂ) (a : ℝ) :=
  ∀ z u : ℂ, ‖u‖=1 → ∀ b B : ℝ, b<0 → 0<B →
    ∃ t, t∈Ioo a 0 ∧ b<t ∧ B<t^2*‖f t-z‖ ∧ (f t-z)/↑‖f t-z‖=u

variable {f : ℝ → ℂ} {a : ℝ}

theorem trigger (h : Sweep f a) (w : ℂ) (hw : ‖w‖=1) : Trigger (turn w f) a := by
  intro c L b neg
  have nw : w≠0 := fun z => by simp [z] at hw
  let z : ℂ := w*c
  have hu : ‖w*Complex.I‖=1 := by simp [hw]
  obtain ⟨t,m,tb,d,p⟩ := h z _ hu (max b (-1)) (max L 1)
    (max_lt neg (by norm_num)) (lt_max_of_lt_right zero_lt_one)
  let R := ‖f t-z‖
  have rp : 0<R := by
    have v := (show (0:ℝ)<max L 1 from lt_max_of_lt_right zero_lt_one).trans d
    by_contra! q
    exact v.not_ge (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) q)
  have q : turn w f t=↑c+Complex.I*↑R := by
    have e : f t-z=w*Complex.I*↑R := (div_eq_iff (by exact_mod_cast rp.ne' : (R:ℂ)≠0)).mp p
    apply mul_left_cancel₀ nw
    rw [turn,←mul_assoc,mul_inv_cancel₀ nw,one_mul]
    unfold z at e
    rw [mul_add,←mul_assoc,←e]
    abel
  have eq : (turn w f t).re=c ∧ (turn w f t).im=R := by simp [q]
  have high : L<t^2*R := (le_max_left ..).trans_lt d
  have small : t^2 ≤ 1 := by nlinarith only [m.2,(max_lt_iff.mp tb).2]
  refine ⟨t,m,(max_lt_iff.mp tb).1,eq.1,?_⟩
  rw [eq.2]
  exact ⟨high.trans_le (mul_le_of_le_one_left rp.le small),high⟩

/-- The same sequence rejects every polynomial degree, using the first
(d+1)(d+2)/2 samples for degree d. L is any prescribed lower envelope. -/
structure Record (f : ℝ → ℂ) (a : ℝ) (x L τ : ℕ → ℝ) : Prop where
  times : StrictMono τ
  domain : ∀ n, τ n∈Ioo a 0
  late : Tendsto τ atTop (𝓝[<] 0)
  levels : ∀ n, (f (τ n)).re=x (rowAt n)
  distinct : StrictMono (fun n => (f (τ n)).im)
  large : ∀ n, L n<τ n^2*(f (τ n)).im

theorem Record.separates {x L τ : ℕ → ℝ} (r : Record f a x L τ)
    (inj : Function.Injective x) {d : ℕ} {P : ℕ → ℝ[X]} (degree : Degree d P)
    (zero : ∀ n < offset (d+1), read d P (f (τ n)).re (f (τ n)).im=0) :
    ∀ m ≤ d, P m=0 :=
  reject inj r.levels r.distinct.injective degree zero

def cutoff (n : ℕ) : ℝ := -(1/((n:ℝ)+1))

theorem below (n : ℕ) : cutoff n<0 := neg_neg_of_pos (by positivity)

theorem record (h : Trigger f a) (x L : ℕ → ℝ) :
    ∃ τ, Record f a x L τ := by
  let I := {t : ℝ // t < 0}
  have step (n : ℕ) (p : I) : ∃ q : I,
      a<q.val ∧ p.val<q.val ∧ cutoff n<q.val ∧ (f q.val).re=x (rowAt n) ∧
        (f p.val).im<(f q.val).im ∧ L n<q.val^2*(f q.val).im := by
    obtain ⟨t,mem,u,k,v,z⟩ := h (x (rowAt n)) (max (f p.val).im (L n))
      (max p.val (cutoff n)) (max_lt p.property (below n))
    exact ⟨⟨t,mem.2⟩,mem.1,(max_lt_iff.mp u).1,(max_lt_iff.mp u).2,k,
      (max_lt_iff.mp v).1,(max_lt_iff.mp z).2⟩
  choose next rule using step
  let s : ℕ → I := Nat.rec (motive:=fun _ => I) ⟨-1,by norm_num⟩ next
  let τ : ℕ → ℝ := fun n => (s (n+1)).val
  have spec (n : ℕ) : a<τ n ∧ (s n).val<τ n ∧ cutoff n<τ n ∧
      (f (τ n)).re=x (rowAt n) ∧ (f (s n).val).im<(f (τ n)).im ∧
      L n<τ n^2*(f (τ n)).im := rule n (s n)
  have neg (n : ℕ) : τ n<0 := (s (n+1)).property
  refine ⟨τ,strictMono_nat_of_lt_succ (fun n => (spec (n+1)).2.1),
    fun n => ⟨(spec n).1,neg n⟩,?_,fun n => (spec n).2.2.2.1,
    strictMono_nat_of_lt_succ (fun n => (spec (n+1)).2.2.2.2.1),fun n => (spec n).2.2.2.2.2⟩
  have lim : Tendsto cutoff atTop (𝓝 0) := by
    unfold cutoff
    simpa only [neg_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).neg
  exact tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le lim tendsto_const_nhds
      (fun n => (spec n).2.2.1.le) (fun n => (neg n).le),Eventually.of_forall neg⟩

end CurvatureProbe
