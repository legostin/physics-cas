module

public import PhysicsCAS.GainExtremes
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option maxHeartbeats 2800000
@[expose] public section
noncomputable section
namespace CopyBound.Gain
open Matrix Finset Nearest Half
open scoped ComplexConjugate

/-! A nearest fit exists for every input. Flattening into a Euclidean
space fixes the metric to the component-wise Frobenius norm. -/

abbrev Space := EuclideanSpace ℂ (Fin 3 × Fin 3)

def pack (Q : Tensor) : Space := WithLp.toLp 2 fun p => Q p.1 p.2
def unpack (x : Space) := Matrix.of fun i j : Fin 3 => x (i,j)

theorem pack_unpack (x : Space) : pack (unpack x)=x := rfl
theorem unpack_pack (Q : Tensor) : unpack (pack Q)=Q := rfl

theorem dist_sq (Q R : Tensor) : dist (pack Q) (pack R)^2 = power (Q-R) := by
  rw [dist_eq_norm,EuclideanSpace.norm_sq_eq,Fintype.sum_prod_type]
  rfl

def cone := {x : Space | Fits (unpack x)}
def loss (Q : Tensor) : ℝ := Metric.infDist (pack Q) cone ^ 2

theorem conditions (Q : Tensor) :
    Fits Q ↔ (∀ i j, Q i j=Q j i) ∧ Q.trace=0 ∧ Cubic.Passes Q := by
  constructor
  · intro f
    refine ⟨?_,?_,Cubic.necessary f⟩
    · obtain ⟨a,z,_,rfl⟩ := f
      have g : (line z).IsSymm := by
        rw [IsSymm]
        ext i j : 1
        exact mul_comm _ _
      exact fun i j => ((g.smul a).sub (isSymm_one.smul (shift a z))).apply j i
    obtain ⟨a,z,_,rfl⟩ := f
    exact zero_trace a z
  rintro ⟨s,t,p⟩
  exact (Cubic.iff_fit (Cubic.shape s t)).mp p

theorem closed : IsClosed cone := by
  simp only [cone,conditions,Set.ofPred_and,Set.ofPred_forall,Cubic.Passes]
  refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j => ?_)
    (IsClosed.inter ?_ (isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_iInter fun k => isClosed_iInter fun l => ?_))
  · simp only [unpack,Matrix.of_apply]
    exact isClosed_eq (PiLp.continuous_apply _ _ _) (PiLp.continuous_apply _ _ _)
  · simp only [trace,diag_apply,unpack,Matrix.of_apply]
    exact isClosed_eq (by fun_prop) continuous_const
  simp only [Cubic.Deviator,I₂,trace,diag_apply,Matrix.sub_apply,Matrix.smul_apply,
    Matrix.mul_apply,unpack,Matrix.of_apply,smul_eq_mul]
  exact isClosed_eq (by fun_prop) (by fun_prop)

theorem least (Q : Tensor) : IsLeast (Errors Q) (loss Q) := by
  have n : cone.Nonempty := ⟨pack (copy 1 0),fits_copy 1 0⟩
  obtain ⟨x,f,h⟩ := closed.exists_infDist_eq_dist n (pack Q)
  refine ⟨⟨unpack x,f,?_⟩,?_⟩
  · rw [loss,h,←dist_sq,pack_unpack]
  rintro _ ⟨R,e,rfl⟩
  rw [loss,←dist_sq]
  exact pow_le_pow_left₀ Metric.infDist_nonneg
    (Metric.infDist_le_dist_of_mem (show pack R ∈ cone from e)) 2

theorem cont {A : ℝ → Tensor} (c : ∀ i j, Continuous fun t => A t i j) :
    Continuous fun t => loss (A t) := by
  have a : Continuous fun t => pack (A t) := by
    exact (PiLp.continuous_toLp _ _).comp (continuous_pi fun p => c p.1 p.2)
  exact ((Metric.continuous_infDist_pt cone).comp a).pow 2

theorem loss_zero {Q : Tensor} (f : Fits Q) : loss Q=0 := by
  have u : loss Q ≤ power (Q-Q) := (least Q).2 ⟨Q,f,rfl⟩
  have k : 0≤loss Q := sq_nonneg _
  simp [power] at u
  exact le_antisymm u k


end CopyBound.Gain
