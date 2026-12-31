module

public import PhysicsCAS.GaugeCeiling
public import Mathlib.Tactic.FunProp

/-! Four powers separate the curvature ratio from all other amplitudes.
The inequality is strict even for a possibly degenerate local minimum. -/
@[expose] public section
noncomputable section
namespace ScaleStability
open Set Filter Topology
set_option maxHeartbeats 1600000

theorem linear {f : ℝ → ℝ} (cont : Continuous f)
    (h : ∀ᶠ s in 𝓝 (0:ℝ), 0 ≤ s*f s) : f 0 = 0 := by
  apply le_antisymm
  · apply le_of_tendsto (cont.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[<] (0:ℝ) ≤ _))
    filter_upwards [self_mem_nhdsWithin,h.filter_mono nhdsWithin_le_nhds] with t ht hb
    exact nonpos_of_mul_nonneg_right hb (show t < 0 from ht)
  · apply ge_of_tendsto (cont.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ _))
    filter_upwards [self_mem_nhdsWithin,h.filter_mono nhdsWithin_le_nhds] with t ht hb
    exact nonneg_of_mul_nonneg_right hb (show 0 < t from ht)

theorem quadratic {f : ℝ → ℝ} (cont : Continuous f)
    (h : ∀ᶠ s in 𝓝 (0:ℝ), 0 ≤ s^2*f s) : ∀ᶠ s in 𝓝 (0:ℝ), 0 ≤ f s := by
  have zero : 0 ≤ f 0 := by
    apply ge_of_tendsto (cont.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ _))
    filter_upwards [self_mem_nhdsWithin,h.filter_mono nhdsWithin_le_nhds] with t ht hb
    exact nonneg_of_mul_nonneg_right hb (sq_pos_of_pos (show 0 < t from ht))
  filter_upwards [h] with t ht
  by_cases he : t=0
  · rwa [he]
  exact nonneg_of_mul_nonneg_right ht (sq_pos_of_ne_zero he)

def remainder (E s : ℝ) :=
  -E*(1287+1716*s+1716*s^2+1287*s^3+715*s^4+286*s^5+78*s^6+13*s^7+s^8)

/-- Multiply the local energy inequality by t^13, and write t=1+s.
The coefficient of t² can have either sign. -/
theorem strict {A K B E : ℝ} (ha : 0<A)
    (h : ∀ᶠ s in 𝓝 (0:ℝ),
      0 ≤ (E-B+A-K) + B*(1+s)^2 - A*(1+s)^3 + K*(1+s)^4 - E*(1+s)^13) :
    143*E < 8*K-3*A := by
  let u := 2*B-3*A+4*K-13*E
  let v := B-3*A+6*K-78*E
  let w := -A+4*K-286*E
  let d := K-715*E
  let g := fun s => d+s*remainder E s
  let f := fun s => v+s*(w+s*g s)
  have h₁ : ∀ᶠ s in 𝓝 (0:ℝ), 0 ≤ s*(u+s*f s) := by
    filter_upwards [h] with s hs
    convert hs using 1
    unfold u f v w g d remainder
    ring
  have hu : u=0 := by
    have z := linear (by unfold f g remainder; fun_prop) h₁
    simpa using z
  have h₂ : ∀ᶠ s in 𝓝 (0:ℝ), 0 ≤ f s := by
    apply quadratic (by unfold f g remainder; fun_prop)
    filter_upwards [h₁] with s hs
    simpa only [hu,zero_add,sq,mul_assoc] using hs
  have hv : 0 ≤ v := by simpa [f] using h₂.self_of_nhds
  have nonzero : v ≠ 0 := by
    intro hz
    have hw : w=0 := by
      have z := linear (f := fun s => w+s*g s) (by unfold g remainder; fun_prop)
        (by simpa only [f,hz,zero_add] using h₂)
      simpa using z
    have hd : 0 ≤ d := by
      have z : ∀ᶠ s in 𝓝 (0:ℝ), 0 ≤ g s := by
        apply quadratic (by unfold g remainder; fun_prop)
        simpa only [f,hz,hw,zero_add,sq,mul_assoc] using h₂
      simpa [g] using z.self_of_nhds
    unfold u at hu
    unfold w at hw
    unfold v at hz
    unfold d at hd
    linarith
  have vp := lt_of_le_of_ne hv (Ne.symm nonzero)
  unfold u at hu
  unfold v at vp
  linarith

def curve (C B A K t : ℝ) := (C+B*t^2-A*t^3+K*t^4)/t^13

theorem sharp {C B A K : ℝ} (ha : 0<A)
    (hm : IsLocalMin (curve C B A K) 1) :
    143*curve C B A K 1 < 8*K-3*A := by
  apply strict (B:=B) ha
  have t : Tendsto (fun s : ℝ => 1+s) (𝓝 0) (𝓝 1) := by
    simpa using ((continuous_const.add continuous_id').continuousAt
      (x:=(0:ℝ)) (f:=fun s : ℝ => 1+s)).tendsto
  filter_upwards [t.eventually hm, t.eventually (Ioi_mem_nhds (show (0:ℝ)<1 by norm_num))] with s h p
  have eq : curve C B A K 1 - B + A - K = C := by simp [curve]; ring
  rw [eq]
  apply sub_nonneg.mpr
  exact (le_div_iff₀ (pow_pos (show 0 < 1+s from p) 13)).mp h

end ScaleStability
