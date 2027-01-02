module

public import SightArea

/-! A single choice of screen spacing for all fixed launches. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
@[expose] public section
noncomputable section

namespace PhysicsCAS.December
open Set Filter MeasureTheory
open scoped Topology ContDiff Matrix Matrix.Norms.Elementwise
open OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
open OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam
open OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Optic
open OAI.MathematicalPhysics.VacuumCollapse.LightFocusing.Beam.Observation

variable {Y : Mfd 3}

def accuracy (k : ℕ) := (k+2)^4

theorem stride_pos (k : ℕ) : 0<stride k := by unfold stride; positivity

theorem stride_small (k : ℕ) : stride k ≤ 1/2 := by
  unfold stride
  exact one_div_le_one_div_of_le (by norm_num) (by simp)

theorem stride_limit : Tendsto stride atTop (𝓝 0) := by
  have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).comp (tendsto_add_atTop_nat 1)
  unfold stride
  simpa [Function.comp_def,add_assoc,one_add_one_eq_two] using h

theorem bound (k : ℕ) : tol (accuracy k) ≤ stride k ^ 4 := by
  unfold tol accuracy stride
  rw [one_div,inv_pow,←one_div,←one_div]
  push_cast
  exact one_div_le_one_div_of_le (by positivity) (by simp)

theorem separates (s : ℝ) (k : ℕ) : |screenTime s k-s|=stride k := by
  unfold screenTime
  split <;> simp [abs_of_pos (stride_pos k)]

theorem stays {s : ℝ} (hs : s∈band) (k : ℕ) : screenTime s k ∈ band \ {s} := by
  have a := stride_pos k
  have b := stride_small k
  refine ⟨?_,fun (h : screenTime s k=s) => ?_⟩
  · unfold screenTime
    split <;> constructor <;> linarith [hs.1,hs.2]
  have v := separates s k
  rw [h,sub_self,abs_zero] at v
  exact a.ne v

theorem screenLimit {z : StateOn Y} (hz : level z∈band) :
    Tendsto (screenTime (level z)) atTop (origin z) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,.of_forall (stays hz)⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  simpa only [Real.dist_eq,separates] using stride_limit

theorem accuracy_limit : Tendsto accuracy atTop atTop := by
  apply tendsto_atTop.mpr
  intro m
  filter_upwards [eventually_ge_atTop m] with i hi
  have a : i+2≤(i+2)^4 := Nat.le_self_pow (by decide) _
  exact (hi.trans (Nat.le_add_right i 2)).trans a

variable [Cover Y] {g : MetricField Y} {z : StateOn Y} {u : Pencil Y}
  {v : ℕ → Pencil Y} {m : ℕ → ℕ} {h : ℕ → ℝ}

theorem fixedRead (clock : goodClock z u)
    (cmp : ∀ᶠ n in atTop, Observation.Comparison g u (v n) (h n) (accuracy (m n)))
    (grow : Tendsto m atTop atTop)
    (t : ℝ) (ht : t∈band) (hne : t≠level z) :
    Tendsto (fun n => observe (v n) t) atTop (𝓝 (observe u t)) ∧
    Tendsto (fun n => areaReading (v n) t) atTop (𝓝 (areaReading u t)) := by
  have eps : Tendsto (fun n => stride (m n)^4) atTop (𝓝 0) := by
    simpa using ((stride_limit.comp grow).pow 4)
  have p (n) : Paired u (v n) t t := ⟨ht,ht,.inl rfl⟩
  have A : Tendsto (fun n => (v n).affine t) atTop (𝓝 (u.affine t)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [cmp,eps.eventually_lt_const hε] with n c he
    rw [Real.dist_eq]
    exact ((c.clock (p n)).trans (bound _)).trans_lt he
  have D : Tendsto (fun n => (v n).D t) atTop (𝓝 (u.D t)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [cmp,eps.eventually_lt_const hε] with n c he
    rw [dist_eq_norm]
    exact ((c.displacement (p n)).trans (bound _)).trans_lt he
  constructor
  case right =>
    have det : Tendsto (fun n => ((v n).D t).det) atTop (𝓝 (u.D t).det) :=
      (continuous_id.matrix_det (R:=ℝ) (n:=Fin 2)).continuousAt.tendsto.comp D
    exact (((A.pow 2).sub det.abs).const_mul 6).div (A.pow 4) (pow_ne_zero _ (clock.unique t ht hne))
  rw [tendsto_matrix]
  intro i j
  exact (((A.mul_const ((1 : Screen) i j)).sub (tendsto_matrix.mp D i j)).const_mul 6).div
    (A.pow 3) (pow_ne_zero _ (clock.unique t ht hne))

theorem simultaneous (shoot : Observation.Shoots g z u) (clock : goodClock z u)
    (cont : ContinuousOn (tide g ∘ u.r) band)
    (focus : (tide g z).trace=focusing g z)
    (vac : ∀ᶠ n in atTop, Tendsto (fun t => (observe (v n) t).trace) (origin z) (𝓝 0) ∧
      Tendsto (areaReading (v n)) (origin z) (𝓝 0))
    (cmp : ∀ᶠ n in atTop, Observation.Comparison g u (v n) (h n) (accuracy (m n)))
    (grow : Tendsto m atTop atTop) : Sight g z u v m := by
  let t := fun n => screenTime (level z) (m n)
  have p (n) : Paired u (v n) (t n) (t n) :=
    let b := (stays shoot.level_mem (m n)).1
    ⟨b,b,.inl rfl⟩
  have w (n) : tol (accuracy (m n)) ≤ |t n-level z|^4 := by
    rw [show |t n-level z|=stride (m n) from separates _ _]
    exact bound _
  have mv := movingRead (v:=v) (t:=t) shoot clock cont
    ((screenLimit shoot.level_mem).comp grow)
    (cmp.mono fun n c => (c.clock (p n)).trans (w n))
    (cmp.mono fun n c => (c.displacement (p n)).trans (w n))
  have base := localRead shoot clock cont
  have clockU : Tendsto u.affine (origin z) (𝓝 0) := by
    rw [←shoot.affine_zero]
    exact ((shoot.clock _ shoot.level_mem).continuousWithinAt.mono sdiff_subset).tendsto
  have clockV : Tendsto (fun n => (v n).affine (t n)) atTop (𝓝 0) := by
    have c : Tendsto (fun n => (v n).affine (t n)-u.affine (t n)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have eps : Tendsto (fun n => stride (m n)^4) atTop (𝓝 0) := by
        simpa using ((stride_limit.comp grow).pow 4)
      apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ eps
      filter_upwards [cmp] with n hn
      rw [Real.norm_eq_abs]
      exact (hn.clock (p n)).trans (bound _)
    have e := c.add (clockU.comp ((screenLimit shoot.level_mem).comp grow))
    simpa only [t,Function.comp_def,sub_add_cancel,zero_add] using e
  refine ⟨fixedRead clock cmp grow,base,?_,?_,vac,mv,?_,?_⟩
  · rw [←focus]
    exact traceLimit base
  · rw [←focus]
    exact areaHere shoot clock cont
  · rw [←focus]
    exact traceLimit mv
  rw [←focus]
  exact areaSmall (v:=v) (t:=t) clockV mv

end PhysicsCAS.December
