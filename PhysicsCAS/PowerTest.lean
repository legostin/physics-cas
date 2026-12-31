module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.LinearCombination

/-! Logarithmic scale tests. No sign information is required for the
two groups at exponents b, c. The rest may include a C² correction. -/
@[expose] public section
noncomputable section
namespace PowerTest
open Set Filter Topology Real
set_option maxHeartbeats 1200000

theorem necessary {f g : ℝ → ℝ} {h : ℝ} (d : ∀ t, HasDerivAt f (g t) t)
    (dd : HasDerivAt g h 0) (hm : IsLocalMin f 0) : g 0 = 0 ∧ 0 ≤ h := by
  have eq := hm.hasDerivAt_eq_zero (d 0)
  refine ⟨eq,?_⟩
  by_contra! bad
  have n := (hasDerivAt_iff_tendsto_slope_left_right.mp dd).2
  have sl : ∀ᶠ t in 𝓝[>] (0:ℝ), slope g 0 t < 0 ∧ f 0 ≤ f t :=
    (n.eventually (gt_mem_nhds bad)).and (hm.filter_mono nhdsWithin_le_nhds)
  obtain ⟨u,hu,s⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp sl
  obtain ⟨b,hb,bu⟩ := exists_between (show 0 < u from hu)
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope f g hb
    (fun t _ => (d t).continuousAt.continuousWithinAt) (fun t _ => d t)
  have hx' : x ∈ Ioo (0:ℝ) u := ⟨hx.1,hx.2.trans bu⟩
  have neg : slope g 0 x < 0 := (s hx').1
  rw [slope_def_field,eq,sub_zero,sub_zero,e] at neg
  exact (not_lt.mpr (div_nonneg (div_nonneg (sub_nonneg.mpr (s ⟨hb,bu⟩).2)
    (sub_nonneg.mpr hb.le)) hx.1.le)) neg

def power (r v t : ℝ) := v*exp (r*t)

theorem diff (r v t : ℝ) : HasDerivAt (power r v) (power r (r*v) t) t := by
  have d := (((hasDerivAt_id' t).const_mul r).exp).const_mul v
  unfold power
  convert d using 1
  ring

def profile (b c a k B C A K : ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  power b B t + power c C t - power a A t + power k K t + f t

def residue (b c r : ℝ) := (r-b)*(r-c)

theorem first (b c a k B C A K : ℝ) {f g : ℝ → ℝ} (d : ∀ t, HasDerivAt f (g t) t)
    (t : ℝ) : HasDerivAt (profile b c a k B C A K f)
      (profile b c a k (b*B) (c*C) (a*A) (k*K) g t) t :=
  ((((diff b B t).add (diff c C t)).sub (diff a A t)).add (diff k K t)).add (d t)

theorem eliminate (b c a k B C A K : ℝ) {f g : ℝ → ℝ} {h : ℝ}
    (d : ∀ t, HasDerivAt f (g t) t) (dd : HasDerivAt g h 0)
    (hm : IsLocalMin (profile b c a k B C A K f) 0) :
    b*c*profile b c a k B C A K f 0 ≤
      residue b c k*K - residue b c a*A + (h - (b+c)*g 0 + b*c*f 0) := by
  have d₂ := ((((diff b (b*B) 0).add (diff c (c*C) 0)).sub
    (diff a (a*A) 0)).add (diff k (k*K) 0)).add dd
  obtain ⟨e,p⟩ := necessary (first b c a k B C A K d) d₂ hm
  simp only [profile,power,mul_zero,exp_zero,mul_one,residue] at e p ⊢
  linear_combination p + (b+c)*e

theorem extra (b c a k r B C A K R : ℝ)
    (hm : IsLocalMin (profile b c a k B C A K (power r R)) 0) :
    b*c*(B+C-A+K+R) ≤ residue b c k*K - residue b c a*A + residue b c r*R := by
  have h := eliminate b c a k B C A K (diff r R) (diff r (r*R) 0) hm
  simp only [profile,power,mul_zero,exp_zero,mul_one,residue] at h ⊢
  linear_combination h

end PowerTest
