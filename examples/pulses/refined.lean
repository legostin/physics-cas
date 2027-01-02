-- The trace is strictly between -2 and 2.
import PhysicsCAS.Pulses

noncomputable section
namespace Generated
open Pulse Polynomial Set
set_option maxHeartbeats 18000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false

private theorem step0 (t : ℝ) : coeff t 0=((0 : ℝ),(1 : ℝ)) := rfl

private theorem step1 (t : ℝ) : coeff t 1=((1 : ℝ) * t^0,(0 : ℝ)) := by
  conv_lhs => rw [show (1:ℕ)=0+1 by decide,coeff,step0]
  apply Prod.ext <;> dsimp <;> ring

private theorem step2 (t : ℝ) : coeff t 2=((1 : ℝ) * t^1,(-1 : ℝ) * t^0) := by
  conv_lhs => rw [show (2:ℕ)=1+1 by decide,coeff,step1]
  apply Prod.ext <;> dsimp <;> ring

private theorem step3 (t : ℝ) : coeff t 3=((-1 : ℝ) * t^0 + (1 : ℝ) * t^2,(-1 : ℝ) * t^1) := by
  conv_lhs => rw [show (3:ℕ)=2+1 by decide,coeff,step2]
  apply Prod.ext <;> dsimp <;> ring

private theorem step4 (t : ℝ) : coeff t 4=((-2 : ℝ) * t^1 + (1 : ℝ) * t^3,(1 : ℝ) * t^0 + (-1 : ℝ) * t^2) := by
  conv_lhs => rw [show (4:ℕ)=3+1 by decide,coeff,step3]
  apply Prod.ext <;> dsimp <;> ring

private theorem step5 (t : ℝ) : coeff t 5=((1 : ℝ) * t^0 + (-3 : ℝ) * t^2 + (1 : ℝ) * t^4,(2 : ℝ) * t^1 + (-1 : ℝ) * t^3) := by
  conv_lhs => rw [show (5:ℕ)=4+1 by decide,coeff,step4]
  apply Prod.ext <;> dsimp <;> ring

private theorem step6 (t : ℝ) : coeff t 6=((3 : ℝ) * t^1 + (-4 : ℝ) * t^3 + (1 : ℝ) * t^5,(-1 : ℝ) * t^0 + (3 : ℝ) * t^2 + (-1 : ℝ) * t^4) := by
  conv_lhs => rw [show (6:ℕ)=5+1 by decide,coeff,step5]
  apply Prod.ext <;> dsimp <;> ring

private theorem step7 (t : ℝ) : coeff t 7=((-1 : ℝ) * t^0 + (6 : ℝ) * t^2 + (-5 : ℝ) * t^4 + (1 : ℝ) * t^6,(-3 : ℝ) * t^1 + (4 : ℝ) * t^3 + (-1 : ℝ) * t^5) := by
  conv_lhs => rw [show (7:ℕ)=6+1 by decide,coeff,step6]
  apply Prod.ext <;> dsimp <;> ring

private theorem step8 (t : ℝ) : coeff t 8=((-4 : ℝ) * t^1 + (10 : ℝ) * t^3 + (-6 : ℝ) * t^5 + (1 : ℝ) * t^7,(1 : ℝ) * t^0 + (-6 : ℝ) * t^2 + (5 : ℝ) * t^4 + (-1 : ℝ) * t^6) := by
  conv_lhs => rw [show (8:ℕ)=7+1 by decide,coeff,step7]
  apply Prod.ext <;> dsimp <;> ring

private theorem step9 (t : ℝ) : coeff t 9=((1 : ℝ) * t^0 + (-10 : ℝ) * t^2 + (15 : ℝ) * t^4 + (-7 : ℝ) * t^6 + (1 : ℝ) * t^8,(4 : ℝ) * t^1 + (-10 : ℝ) * t^3 + (6 : ℝ) * t^5 + (-1 : ℝ) * t^7) := by
  conv_lhs => rw [show (9:ℕ)=8+1 by decide,coeff,step8]
  apply Prod.ext <;> dsimp <;> ring

private theorem step10 (t : ℝ) : coeff t 10=((5 : ℝ) * t^1 + (-20 : ℝ) * t^3 + (21 : ℝ) * t^5 + (-8 : ℝ) * t^7 + (1 : ℝ) * t^9,(-1 : ℝ) * t^0 + (10 : ℝ) * t^2 + (-15 : ℝ) * t^4 + (7 : ℝ) * t^6 + (-1 : ℝ) * t^8) := by
  conv_lhs => rw [show (10:ℕ)=9+1 by decide,coeff,step9]
  apply Prod.ext <;> dsimp <;> ring

namespace Test0

def G (t : ℝ) := (-1 : ℝ) * t^0 + (-1 : ℝ) * t^1 + (1 : ℝ) * t^2

def good (M : Mat) : Prop := Acts M 5 (-1 : ℝ) ∧ Acts M 10 (1 : ℝ)

theorem criterion : ∀ M, M.det=1 → -2<M.tr → M.tr<2 → (good M ↔ G M.tr=0) := by
  intro M d l r
  unfold good G
  simp only [scalarTest d l r,step5, step10]
  constructor
  · rintro ⟨⟨a0, a1⟩, ⟨a2, a3⟩⟩
    linear_combination ((-1 : ℝ) * M.tr^0)*a0 + ((-1 : ℝ) * M.tr^1)*a1
  · intro h
    refine ⟨⟨?_,?_⟩, ⟨?_,?_⟩⟩
    · linear_combination ((-1 : ℝ) * M.tr^0 + (1 : ℝ) * M.tr^1 + (1 : ℝ) * M.tr^2)*h
    · linear_combination ((-1 : ℝ) * M.tr^0 + (-1 : ℝ) * M.tr^1)*h
    · linear_combination ((-5 : ℝ) * M.tr^1 + (5 : ℝ) * M.tr^2 + (10 : ℝ) * M.tr^3 + (-5 : ℝ) * M.tr^4 + (-6 : ℝ) * M.tr^5 + (1 : ℝ) * M.tr^6 + (1 : ℝ) * M.tr^7)*h
    · linear_combination ((2 : ℝ) * M.tr^0 + (-2 : ℝ) * M.tr^1 + (-6 : ℝ) * M.tr^2 + (4 : ℝ) * M.tr^3 + (5 : ℝ) * M.tr^4 + (-1 : ℝ) * M.tr^5 + (-1 : ℝ) * M.tr^6)*h

private def P : ℝ[X] := C (-1 : ℝ) * X^0 + C (-1 : ℝ) * X^1 + C (1 : ℝ) * X^2

private theorem link (t : ℝ) : P.eval t=G t := by
  simp [P,G]

private theorem size : P.natDegree ≤ 2 :=
  (degreeSum (degreeSum (degreeTerm _ (by decide)) (degreeTerm _ (by decide))) (degreeTerm _ (by decide)))

theorem spectrum :
    ∃ r0 r1 : ℝ,
    r0 ∈ Ioo (-24157817/39088169 : ℝ) (-39088169/63245986 : ℝ) ∧
    r1 ∈ Ioo (102334155/63245986 : ℝ) (63245986/39088169 : ℝ) ∧
    ∀ x : ℝ, G x=0 ↔ x=r0 ∨ x=r1 := by
  obtain ⟨r0,b0,h0⟩ := bracket (f:=G) (a:=(-24157817/39088169 : ℝ)) (b:=(-39088169/63245986 : ℝ))
    (by unfold G; fun_prop) (by norm_num) (by norm_num [G])
  obtain ⟨r1,b1,h1⟩ := bracket (f:=G) (a:=(102334155/63245986 : ℝ)) (b:=(63245986/39088169 : ℝ))
    (by unfold G; fun_prop) (by norm_num) (by norm_num [G])
  refine ⟨r0, r1, b0, b1, ?_⟩
  have t0 : r0<r1 := by linarith only [b0.2,b1.1]
  let Z : Finset ℝ := {r0,r1}
  have count : Z.card=2 := by simp [Z, (t0).ne]
  have cover : ∀ x ∈ Z, G x=0 := by
    intro x hx
    simp only [Z,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact h0
    · exact h1
  intro x
  rw [complete (f:=G) (p:=P) (Z:=Z) link (by norm_num [G]) (by rw [count]; exact size) cover]
  simp [Z]

theorem realization : ∀ t, -2<t → t<2 → G t=0 → ∀ h, Bump h → ∀ r,
      ∃ z A B, Pair h r z t A B ∧ good (B.mul A) ∧ good (A.mul B) :=
  fun _ l r h _ b q => atlas good G criterion l r h b q

def Result : Prop := (∀ M : Mat, M.det=1 → -2<M.tr → M.tr<2 → (good M ↔ G M.tr=0)) ∧
    (∃ r0 r1 : ℝ,
    r0 ∈ Ioo (-24157817/39088169 : ℝ) (-39088169/63245986 : ℝ) ∧
    r1 ∈ Ioo (102334155/63245986 : ℝ) (63245986/39088169 : ℝ) ∧
    ∀ x : ℝ, G x=0 ↔ x=r0 ∨ x=r1) ∧
    (∀ t, -2<t → t<2 → G t=0 → ∀ h, Bump h → ∀ r,
      ∃ z A B, Pair h r z t A B ∧ good (B.mul A) ∧ good (A.mul B))

theorem checked : Result := ⟨criterion,spectrum,realization⟩

end Test0

theorem constraints :
    Test0.Result :=
  Test0.checked

end Generated

#print axioms Generated.constraints
#print axioms LinearFlow.solve
#print axioms Pulse.rays
#print axioms Pulse.wronskian
#print axioms Pulse.Frame.carry
#print axioms Pulse.forceZero
#print axioms Pulse.firstLoss
#print axioms Pulse.Family.focus
#print axioms Pulse.Family.band
#print axioms Pulse.shoot
#print axioms Pulse.tune
#print axioms Pulse.smoothPulse
#print axioms Pulse.balance
#print axioms Pulse.Pair.both
#print axioms Pulse.powerFormula
#print axioms Pulse.scalarTest
#print axioms Pulse.runPair
#print axioms Pulse.complete
#print axioms Pulse.bracket
#print axioms Pulse.atlas
#print axioms Pulse.firstFocus
#print axioms Pulse.strength
#print axioms Pulse.peakBound
#print axioms Pulse.tunedLower
#print axioms Pulse.limited
#print axioms Pulse.robust
#print axioms Pulse.distinctRatios
#print axioms Brinkmann.inverse
#print axioms Brinkmann.symmetric
#print axioms Brinkmann.compatible
#print axioms Brinkmann.trace
#print axioms Brinkmann.tide
#print axioms Brinkmann.closed
#print axioms Brinkmann.free
#print axioms Brinkmann.null
#print axioms Brinkmann.source
#print axioms Brinkmann.train
#print axioms Brinkmann.components
#print axioms Brinkmann.trajectory
#print axioms Brinkmann.Geodesic.rays
#print axioms Brinkmann.Geodesic.increment
#print axioms Brinkmann.mirror
#print axioms Brinkmann.realize
#print axioms Brinkmann.Match.read
#print axioms Brinkmann.Match.matter
#print axioms Brinkmann.extremes
