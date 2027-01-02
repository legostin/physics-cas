module

public import PhysicsCAS.SeparateTest
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1200000
@[expose] public section
noncomputable section
namespace Cross.Separate

variable {K : Type*} [Field K] [CharZero K]

/-! A complete differential criterion for a single rational
observation. The interface takes polynomial coefficient tables
and verifiable numerator/denominator identities. -/

variable {D E : Op K} {z t U V a b c d f r i j σ g N L J h : K}

theorem criterion {p q A B P R W X Y Z m n : K}
    (normal : Normal D E p q)
    (first : Motion D E z t p U a b)
    (second : Motion D E z t q V c d)
    (test : Motion D E z t f r i j) (mode : σ≠0)
    (num : U*(i*d-j*c)=g*N) (den : (a*d-b*c)*r*σ=g*L)
    (gradient : Gradient D E z t N A B)
    (bottom : Gradient D E z t L P R)
    (u : A*L-N*P=W) (v : B*L-N*R=X)
    (num2 : a*X-b*W=h*Y) (den2 : L^2=h*Z)
    (table : List (List K)) (value : Y=grid z t table) (fixed : still D E table)
    (s : E m=0) (t0 : m*Y=n) (weighted : List (List K))
    (coeff : n=grid z t weighted) (fr : still D E weighted) :
    ((a*d-b*c)≠0 ∧ L≠0 ∧ Z≠0) ∧
    (E (D f/σ)=0 ↔ ∀ row ∈ table, ∀ x ∈ row, x=0) ∧
    (E (m*(D f/σ))=0 ↔ ∀ row ∈ weighted, ∀ x ∈ row, x=0) := by
  have basis := normal.chart first second
  obtain ⟨ok,x⟩ := basis.slope test mode num den
  have motion := gradient.div bottom ok u v
  have answer := basis.response motion x num2 den2
  refine ⟨⟨basis.jac,ok,answer.nz⟩,basis.check answer.nz answer.rate table value fixed,?_⟩
  have w := times answer.rate s
  rw [t0] at w
  exact basis.check answer.nz w weighted coeff fr

end Cross.Separate
