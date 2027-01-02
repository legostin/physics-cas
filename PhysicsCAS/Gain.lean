module

public import PhysicsCAS.GainPath
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option maxHeartbeats 2800000
@[expose] public section
noncomputable section
namespace CopyBound.Gain
open Matrix Finset Nearest Half
open scoped ComplexConjugate

/-! Exact information about an individual best error from two summaries.
p is total Frobenius power. m is the full complex quadratic trace. -/

def range (p : ℝ) (m : ℂ) := {l : ℝ | ∃ Q, Data Q p m ∧ IsLeast (Errors Q) l}
def radius (p : ℝ) (m : ℂ) := p/2-‖m‖/4

theorem spectrum (p : ℝ) (m : ℂ) (l : ℝ) :
    l ∈ range p m ↔ ‖m‖≤p ∧ 0≤l ∧ l≤radius p m := by
  constructor
  · rintro ⟨Q,⟨s,t,x,y⟩,z⟩
    obtain ⟨R,f,g⟩ := z.1
    obtain ⟨T,b,v⟩ := bound s t
    rw [allowance,x,y] at v
    exact ⟨by rw [←x,←y]; exact trace_norm s, g ▸ nonneg (Q-R),
      (z.2 ⟨T,b,rfl⟩).trans v⟩
  rintro ⟨a,b,c⟩
  exact connect a b c

def SomeFit (p : ℝ) (m : ℂ) (b : ℝ) :=
  ∃ Q, Data Q p m ∧ Feasible Q b

def SomeMiss (p : ℝ) (m : ℂ) (b : ℝ) :=
  ∃ Q, Data Q p m ∧ ¬ Feasible Q b

theorem some_fit (p : ℝ) (m : ℂ) (b : ℝ) :
    SomeFit p m b ↔ ‖m‖≤p ∧ 0≤b := by
  constructor
  · rintro ⟨Q,⟨s,_,x,y⟩,R,_,v⟩
    exact ⟨by rw [←x,←y]; exact trace_norm s,(nonneg _).trans v⟩
  rintro ⟨h,v⟩
  obtain ⟨Q,d,g⟩ := zero_fit h
  exact ⟨Q,d,Q,g,by simpa [power] using v⟩

theorem some_miss (p : ℝ) (m : ℂ) (b : ℝ) :
    SomeMiss p m b ↔ ‖m‖≤p ∧ b<radius p m := by
  constructor
  · rintro ⟨Q,⟨s,t,x,y⟩,bad⟩
    obtain ⟨T,f,g⟩ := bound s t
    rw [allowance,x,y] at g
    exact ⟨by rw [←x,←y]; exact trace_norm s,
      lt_of_not_ge (fun e => bad ⟨T,f,g.trans e⟩)⟩
  rintro ⟨h,v⟩
  obtain ⟨Q,d,g⟩ := worst h
  refine ⟨Q,d,?_⟩
  rintro ⟨R,f,k⟩
  exact v.not_ge ((g.2 ⟨R,f,rfl⟩).trans k)

theorem overlap :
    (∀ Q : Tensor, Q.IsSymm → Q.trace=0 →
      ∃ R, Fits R ∧ power (Q-R)≤power Q/2-‖I₂ Q‖/4) ∧
    (∀ Q : Tensor, IsLeast (Errors Q) (loss Q)) ∧
    (∀ p m l, (∃ Q, Data Q p m ∧ IsLeast (Errors Q) l) ↔
      ‖m‖≤p ∧ 0≤l ∧ l≤p/2-‖m‖/4) ∧
    (∀ p m b, SomeFit p m b ↔ ‖m‖≤p ∧ 0≤b) ∧
    (∀ p m b, SomeMiss p m b ↔ ‖m‖≤p ∧ b<p/2-‖m‖/4) ∧
    (∀ p m, ‖m‖≤p → ∃ Q, Data Q p m ∧ Fits Q) :=
  ⟨fun _ => bound,least,spectrum,some_fit,some_miss,fun _ _ => zero_fit⟩


end CopyBound.Gain
