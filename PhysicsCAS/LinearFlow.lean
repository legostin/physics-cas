module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Topology.Order.ProjIcc

/-! Solve a jointly parametrized ODE on a fixed compact interval. A single
contraction on continuous functions of parameter and time gives continuous
dependence as well as existence. Use the exponentially weighted norm, written
as a change of variables. -/
@[expose] public section
noncomputable section
namespace LinearFlow
open Set Real MeasureTheory Function
open scoped NNReal
set_option maxHeartbeats 1600000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Control (f : ℝ → ℝ → E → E) (K T : ℝ) : Prop where
  pos : 0<K
  length : 0≤T
  cont : Continuous (fun q : ℝ × ℝ × E => f q.1 q.2.1 q.2.2)
  lip : ∀ z ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) T, ∀ x y,
    ‖f z t x-f z t y‖ ≤ K * ‖x-y‖

abbrev Zone (T : ℝ) := Icc (0:ℝ) 1 × Icc (0:ℝ) T

variable {K T : ℝ} {f : ℝ → ℝ → E → E} (h : Control f K T) (v : E)

def Control.point (h : Control f K T) (z t : ℝ) : Zone T :=
  ⟨projIcc _ _ zero_le_one z,projIcc _ _ h.length t⟩

def Control.rhs (h : Control f K T) (x : C(Zone T,E)) (z t : ℝ) :=
  f z t (exp (2*K*t) • x (h.point z t))

theorem Control.reg (h : Control f K T) (x : C(Zone T,E)) :
    Continuous (uncurry (h.rhs x)) := by
  exact h.cont.comp (show Continuous fun p : ℝ × ℝ =>
    (p.1,p.2,exp (2*K*p.2) • x (h.point p.1 p.2)) by unfold point; fun_prop)

def Control.path (h : Control f K T) (v : E) (x : C(Zone T,E)) (z t : ℝ) :=
  v + ∫ u in (0:ℝ)..t, h.rhs x z u

theorem Control.regPath (h : Control f K T) (v : E) (x : C(Zone T,E)) :
    Continuous (uncurry (h.path v x)) := by
  exact continuous_const.add
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f:=fun p : ℝ × ℝ => h.rhs x p.1)
      ((h.reg x).comp (show Continuous fun p : (ℝ × ℝ) × ℝ => (p.1.1,p.2) by fun_prop))
      continuous_snd)

def Control.iter (h : Control f K T) (v : E) (x : C(Zone T,E)) : C(Zone T,E) :=
  ⟨fun p => exp (-(2*K*p.2.val)) • h.path v x p.1 p.2,
    Continuous.smul (by fun_prop) ((h.regPath v x).comp
      (show Continuous fun p : Zone T => (p.1.val,p.2.val) by fun_prop))⟩

theorem Control.bound (h : Control f K T) (x y : C(Zone T,E))
    {z t : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) T) :
    ‖h.rhs x z t-h.rhs y z t‖ ≤ K*‖x-y‖*exp (2*K*t) := by
  apply (h.lip z hz t ht _ _).trans
  rw [←smul_sub,norm_smul,Real.norm_of_nonneg (exp_pos _).le]
  have m : ‖x (h.point z t)-y (h.point z t)‖ ≤ ‖x-y‖ :=
    (x-y).norm_coe_le_norm _
  rw [mul_comm (exp _),←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left m h.pos.le) (exp_pos _).le

theorem Control.half (h : Control f K T) (v : E) (x y : C(Zone T,E)) (p : Zone T) :
    ‖h.iter v x p-h.iter v y p‖ ≤ 1/2 * ‖x-y‖ := by
  have k := h.pos
  let z := p.1.val
  let t := p.2.val
  have cc (a : C(Zone T,E)) : Continuous (h.rhs a z) :=
    (h.reg a).comp (show Continuous fun u : ℝ => (z,u) by fun_prop)
  change ‖exp (-(2*K*t)) • h.path v x z t-exp (-(2*K*t)) • h.path v y z t‖ ≤ _
  rw [←smul_sub,norm_smul,Real.norm_of_nonneg (exp_pos _).le,path,path,
      add_sub_add_left_eq_sub,←intervalIntegral.integral_sub
      ((cc x).intervalIntegrable _ _) ((cc y).intervalIntegrable _ _)]
  have m : ‖∫ u in (0:ℝ)..t, h.rhs x z u-h.rhs y z u‖ ≤
      ∫ u in (0:ℝ)..t, K*‖x-y‖*exp (2*K*u) := by
    apply intervalIntegral.norm_integral_le_of_norm_le p.2.property.1 _
      (by apply Continuous.intervalIntegrable; fun_prop)
    exact Filter.Eventually.of_forall fun u hu =>
      h.bound x y p.1.property ⟨hu.1.le,hu.2.trans p.2.property.2⟩
  apply (mul_le_mul_of_nonneg_left m (exp_pos _).le).trans
  have nk : 2*K≠0 := by positivity
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left exp nk,
      mul_zero,integral_exp,smul_eq_mul,exp_zero,exp_neg]
  field_simp
  nlinarith [norm_nonneg (x-y)]

theorem Control.contract (h : Control f K T) (v : E) :
    ContractingWith (1/2 : ℝ≥0) (h.iter v) := by
  refine ⟨by norm_num,lipschitzWith_iff_dist_le_mul.mpr fun x y => ?_⟩
  rw [dist_eq_norm,dist_eq_norm]
  simp only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
  exact ((h.iter v x-h.iter v y).norm_le (by positivity)).mpr (h.half v x y)

theorem solve [CompleteSpace E] (h : Control f K T) (v : E) :
    ∃ y : ℝ → ℝ → E, Continuous (uncurry y) ∧ (∀ z, y z 0=v) ∧
      ∀ z ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) T, HasDerivAt (y z) (f z t (y z t)) t := by
  let x := ContractingWith.fixedPoint _ (h.contract v)
  have fix : h.iter v x=x := (h.contract v).fixedPoint_isFixedPt
  refine ⟨h.path v x,h.regPath v x,fun z => by simp [Control.path],?_⟩
  intro z hz t ht
  have u : x (h.point z t)=exp (-(2*K*t)) • h.path v x z t := by
    have eq := (congrArg (fun a : C(Zone T,E) => a (h.point z t)) fix).symm
    simpa only [Control.point,Control.iter,ContinuousMap.coe_mk,
      projIcc_of_mem zero_le_one hz,projIcc_of_mem h.length ht] using eq
  have reg : Continuous (h.rhs x z) :=
    (h.reg x).comp (show Continuous fun s : ℝ => (z,s) by fun_prop)
  have val : h.rhs x z t=f z t (h.path v x z t) := by
    rw [Control.rhs,u,smul_smul,←exp_add,add_neg_cancel,exp_zero,one_smul]
  have a := intervalIntegral.integral_hasDerivAt_right
    (reg.intervalIntegrable 0 t) reg.aestronglyMeasurable.stronglyMeasurableAtFilter reg.continuousAt
  rw [val] at a
  exact a.const_add v

end LinearFlow
