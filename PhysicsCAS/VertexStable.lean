module

public import PhysicsCAS.Vertex

/-! One optical observation per approximate beam, even when both time scales vary. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace Vertex
open Set Filter
open scoped Topology

variable {I : Set ℝ} {s m T : ℝ} {a l x p c : ℝ → ℝ}
variable {ι : Type*} {L : Filter ι} {A B X Y d t : ι → ℝ}

theorem quarter (hd : Tendsto d L (𝓝 0)) (n : ∀ᶠ i in L, d i≠0)
    (e : ∀ᶠ i in L, |B i - A i| ≤ |d i|^4) :
    Tendsto (fun i => (B i-A i)/(d i)^3) L (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (.of_forall (fun _ => norm_nonneg _)) _ (tendsto_zero_iff_norm_tendsto_zero.mp hd)
  filter_upwards [n,e] with i hi he
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_pow]
  rw [div_le_iff₀ (pow_pos (abs_pos.mpr hi) 3)]
  exact he.trans_eq (by ring)

theorem stable
    (hd : Tendsto d L (𝓝 0)) (n : ∀ᶠ i in L, d i≠0)
    (nonzero : ∀ᶠ i in L, A i≠0)
    (rate : Tendsto (fun i => A i/d i) L (𝓝 s)) (reg : s≠0)
    (value : Tendsto (fun i => read m (A i) (X i)) L (𝓝 T))
    (clock : Tendsto (fun i => (B i-A i)/d i^3) L (𝓝 0))
    (displ : Tendsto (fun i => (Y i-X i)/d i^3) L (𝓝 0)) :
    Tendsto (fun i => read m (B i) (Y i)) L (𝓝 T) := by
  have den : Tendsto (fun i => B i/d i) L (𝓝 s) := by
    have w := rate.add (clock.mul (hd.pow 2))
    rw [zero_mul,add_zero] at w
    apply w.congr'
    filter_upwards [n] with i hi
    field_simp
    ring
  have num := (value.mul (rate.pow 3)).add
    (((clock.mul_const m).sub displ).const_mul 6)
  have res := num.div (den.pow 3) (pow_ne_zero _ reg)
  rw [zero_mul, sub_zero, mul_zero,add_zero,mul_div_cancel_right₀ T (pow_ne_zero 3 reg)] at res
  apply res.congr'
  filter_upwards [n,nonzero,den.eventually_ne reg] with i hi hj hk
  have z : B i≠0 := by intro eq; rw [eq, zero_div] at hk; contradiction
  simp only [Pi.div_apply, read]
  field_simp
  ring

/-- Observations need not be derivatives and need not use a common affine clock. -/
theorem recover (h : Clock I s a l) (r : Ray I s m l x p c)
    (q : Tendsto (fun t => c t/a t) (𝓝[I \ {s}] s) (𝓝 T))
    (ht : Tendsto t L (𝓝[I \ {s}] s))
    (errA : ∀ᶠ i in L, |B i - a (t i)| ≤ |t i - s|^4)
    (errX : ∀ᶠ i in L, |Y i - x (t i)| ≤ |t i - s|^4) :
    Tendsto (fun i => read m (B i) (Y i)) L (𝓝 T) := by
  have d : Tendsto (fun i => t i-s) L (𝓝 0) := by
    simpa only [sub_self] using ((tendsto_nhdsWithin_iff.mp ht).1.sub_const s)
  have hf := (tendsto_nhdsWithin_iff.mp ht).2
  have pos : ∀ᶠ i in L, t i-s ≠ 0 := hf.mono fun _ v => sub_ne_zero.mpr v.2
  have ha := (hasDerivWithinAt_iff_tendsto_slope.mp (h.rate s h.mem)).comp ht
  simp only [Function.comp_def,slope_def_field,h.zero,sub_zero] at ha
  exact stable (d:=fun i => t i-s) (A:=fun i => a (t i)) (X:=fun i => x (t i)) d pos
    (hf.mono fun _ v => h.unique _ v.1 v.2) ha (h.regular s h.mem)
    ((cubic h r q).comp ht) (quarter d pos errA) (quarter d pos errX)

end Vertex
