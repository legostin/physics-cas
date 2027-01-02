module

public import PhysicsCAS.RosenEnvelope

/-! A polynomial primitive certifies the change in the mean Ricci
contraction in the shared optical clock. This is not an energy fraction
of the spacetime. -/
@[expose] public section
noncomputable section
namespace Rosen
open Real MeasureTheory Axis
set_option maxHeartbeats 2300000

def witness (r : ℝ → ℝ) (m t : ℝ) := m*t+sin t*cos t*r (sin t^2)

structure Average (d r a : ℝ → ℝ) (m : ℝ) : Prop where
  positive : 0<m
  diff : ∀ x, HasDerivAt r (a x) x
  identity : ∀ x, strain d x=m+(1-2*x)*r x+2*x*(1-x)*a x

def signal (w d : ℝ → ℝ) (s : ℝ) := ricci (gamma w d) s S S/2
def mean (w d : ℝ → ℝ) := (∫ s in (0:ℝ)..π, signal w d s)/π

variable {p d q r a : ℝ → ℝ} {c M m : ℝ} {n : ℕ}

theorem primitiveSpeed (h : Average d r a m) (s : ℝ) :
    HasDerivAt (witness r m) (speed d s ^ 2) s := by
  have g := (hasDerivAt_sin s).mul (hasDerivAt_cos s)
  have j := (h.diff _).comp s ((hasDerivAt_sin s).fun_pow 2)
  have e := ((hasDerivAt_id' s).const_mul m).add (g.mul j)
  rw [squareSpeed,h.identity]
  have t : cos s^2=1-sin s^2 := by linarith [sin_sq_add_cos_sq s]
  convert e using 1
  · rfl
  simp only [Pi.mul_apply,Function.comp_apply]
  linear_combination -(r (sin s^2)+2*sin s^2*a (sin s^2))*t

theorem moments (hd : Continuous d) (h : Average d r a m) (hn : 0<n) :
    (∫ s in (0:ℝ)..π, slope d n s^2) = (n:ℝ)^2*(m*π) := by
  have u : Continuous (speed d) := by unfold speed; fun_prop
  have e : (∫ s in (0:ℝ)..π, speed d s^2)=m*π := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => primitiveSpeed h s) ((u.pow 2).intervalIntegrable _ _)]
    simp [witness]
  exact (gradient u (repeatedSpeed d) hn).trans (by rw [e])

theorem meanValue (hd : Continuous d) (h : Average d r a m) (hn : 0<n) {e : ℝ → ℝ}
    (sol : Solution (profile p n) (slope d n) e) :
    mean (profile p n) (slope d n)=1-(n:ℝ)^2*m := by
  have u : Continuous (fun s => slope d n s^2) := sol.strainRegular.continuous.pow 2
  have t : signal (profile p n) (slope d n) = fun s => 1-slope d n s^2 := funext (reading sol)
  rw [mean,t,intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (u.intervalIntegrable _ _),intervalIntegral.integral_const,moments hd h hn]
  have := pi_pos
  simp only [smul_eq_mul]
  field_simp
  ring

theorem effect (h : Envelope p d q c M) (ha : Average d r a m)
    (hn : 0<n) (ok : (n:ℝ)^2*M≤1) :
    ∃ e, Solution (profile p n) (slope d n) e ∧
      mean (profile p n) (slope d n)=1-(n:ℝ)^2*m ∧
      (∀ z, data area (profile p n) z π=data area (phase p) z π) ∧
      (∀ s, signal (profile p n) (slope d n) s=1-(n:ℝ)^2*strain d (clock n s)) := by
  obtain ⟨e,sol⟩ := (threshold h hn).mpr ok
  refine ⟨e,sol,meanValue h.second.continuous ha hn sol,same h hn,?_⟩
  intro s
  rw [signal,reading sol,scalar]

end Rosen
