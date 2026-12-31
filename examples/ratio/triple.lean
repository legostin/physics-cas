-- Upper witnesses and sharpness apply only to the strict polynomial tests.
import PhysicsCAS.Ratio

noncomputable section
namespace Generated
set_option maxHeartbeats 13000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false

def rawF (x0 x1 x2 x3 : ℝ) :=
    (-1 : ℝ) * x0 * x1 * x2 +
    (1 : ℝ) * x3^3

def rawG (x0 x1 x2 x3 : ℝ) :=
    (-1 : ℝ) * x0 * x1 * x2 +
    (1 : ℝ) * x3^3

def Holds (n : ℝ) : Prop := ∀ x0 x1 x2 e : ℝ,
  0 ≤ x0 → 0 ≤ x1 → 0 ≤ x2 → 0 < e → rawF x0 x1 x2 e < 0 → rawG x0 x1 x2 e < 0 →
  n*e < (0 : ℝ)*e + ((1 : ℝ)*x0 + (1 : ℝ)*x1 + (1 : ℝ)*x2)

def fRoot (x0 x1 x2 x3 : ℝ) :=
    (1/27 : ℝ) * x0^3 +
    (1/9 : ℝ) * x0^2 * x1 +
    (1/9 : ℝ) * x0^2 * x2 +
    (1/9 : ℝ) * x0^2 * x3 +
    (1/9 : ℝ) * x0 * x1^2 +
    (-7/9 : ℝ) * x0 * x1 * x2 +
    (2/9 : ℝ) * x0 * x1 * x3 +
    (1/9 : ℝ) * x0 * x2^2 +
    (2/9 : ℝ) * x0 * x2 * x3 +
    (1/9 : ℝ) * x0 * x3^2 +
    (1/27 : ℝ) * x1^3 +
    (1/9 : ℝ) * x1^2 * x2 +
    (1/9 : ℝ) * x1^2 * x3 +
    (1/9 : ℝ) * x1 * x2^2 +
    (2/9 : ℝ) * x1 * x2 * x3 +
    (1/9 : ℝ) * x1 * x3^2 +
    (1/27 : ℝ) * x2^3 +
    (1/9 : ℝ) * x2^2 * x3 +
    (1/9 : ℝ) * x2 * x3^2 +
    (1/27 : ℝ) * x3^3

def gRoot (x0 x1 x2 x3 : ℝ) :=
    (1/27 : ℝ) * x0^3 +
    (1/9 : ℝ) * x0^2 * x1 +
    (1/9 : ℝ) * x0^2 * x2 +
    (1/9 : ℝ) * x0^2 * x3 +
    (1/9 : ℝ) * x0 * x1^2 +
    (-7/9 : ℝ) * x0 * x1 * x2 +
    (2/9 : ℝ) * x0 * x1 * x3 +
    (1/9 : ℝ) * x0 * x2^2 +
    (2/9 : ℝ) * x0 * x2 * x3 +
    (1/9 : ℝ) * x0 * x3^2 +
    (1/27 : ℝ) * x1^3 +
    (1/9 : ℝ) * x1^2 * x2 +
    (1/9 : ℝ) * x1^2 * x3 +
    (1/9 : ℝ) * x1 * x2^2 +
    (2/9 : ℝ) * x1 * x2 * x3 +
    (1/9 : ℝ) * x1 * x3^2 +
    (1/27 : ℝ) * x2^3 +
    (1/9 : ℝ) * x2^2 * x3 +
    (1/9 : ℝ) * x2 * x3^2 +
    (1/27 : ℝ) * x3^3

def fRootL (x0 x1 x2 x3 : ℝ) :=
    (1/27 : ℝ) * x0^3 +
    (2/9 : ℝ) * x0^2 * x1 +
    (1/9 : ℝ) * x0^2 * x2 +
    (1/9 : ℝ) * x0^2 * x3 +
    (4/9 : ℝ) * x0 * x1^2 +
    (-5/9 : ℝ) * x0 * x1 * x2 +
    (4/9 : ℝ) * x0 * x1 * x3 +
    (1/9 : ℝ) * x0 * x2^2 +
    (2/9 : ℝ) * x0 * x2 * x3 +
    (1/9 : ℝ) * x0 * x3^2 +
    (8/27 : ℝ) * x1^3 +
    (-5/9 : ℝ) * x1^2 * x2 +
    (4/9 : ℝ) * x1^2 * x3 +
    (2/9 : ℝ) * x1 * x2^2 +
    (4/9 : ℝ) * x1 * x2 * x3 +
    (2/9 : ℝ) * x1 * x3^2 +
    (1/27 : ℝ) * x2^3 +
    (1/9 : ℝ) * x2^2 * x3 +
    (1/9 : ℝ) * x2 * x3^2 +
    (1/27 : ℝ) * x3^3

def gRootL (x0 x1 x2 x3 : ℝ) :=
    (1/27 : ℝ) * x0^3 +
    (2/9 : ℝ) * x0^2 * x1 +
    (1/9 : ℝ) * x0^2 * x2 +
    (1/9 : ℝ) * x0^2 * x3 +
    (4/9 : ℝ) * x0 * x1^2 +
    (-5/9 : ℝ) * x0 * x1 * x2 +
    (4/9 : ℝ) * x0 * x1 * x3 +
    (1/9 : ℝ) * x0 * x2^2 +
    (2/9 : ℝ) * x0 * x2 * x3 +
    (1/9 : ℝ) * x0 * x3^2 +
    (8/27 : ℝ) * x1^3 +
    (-5/9 : ℝ) * x1^2 * x2 +
    (4/9 : ℝ) * x1^2 * x3 +
    (2/9 : ℝ) * x1 * x2^2 +
    (4/9 : ℝ) * x1 * x2 * x3 +
    (2/9 : ℝ) * x1 * x3^2 +
    (1/27 : ℝ) * x2^3 +
    (1/9 : ℝ) * x2^2 * x3 +
    (1/9 : ℝ) * x2 * x3^2 +
    (1/27 : ℝ) * x3^3

def fRootLL (x0 x1 x2 x3 : ℝ) :=
    (1/27 : ℝ) * x0^3 +
    (2/9 : ℝ) * x0^2 * x1 +
    (1/3 : ℝ) * x0^2 * x2 +
    (1/9 : ℝ) * x0^2 * x3 +
    (4/9 : ℝ) * x0 * x1^2 +
    (1/3 : ℝ) * x0 * x1 * x2 +
    (4/9 : ℝ) * x0 * x1 * x3 +
    (2/3 : ℝ) * x0 * x2 * x3 +
    (1/9 : ℝ) * x0 * x3^2 +
    (8/27 : ℝ) * x1^3 +
    (1/3 : ℝ) * x1^2 * x2 +
    (4/9 : ℝ) * x1^2 * x3 +
    (4/3 : ℝ) * x1 * x2 * x3 +
    (2/9 : ℝ) * x1 * x3^2 +
    (1 : ℝ) * x2^2 * x3 +
    (1/3 : ℝ) * x2 * x3^2 +
    (1/27 : ℝ) * x3^3

def gRootLL (x0 x1 x2 x3 : ℝ) :=
    (1/27 : ℝ) * x0^3 +
    (2/9 : ℝ) * x0^2 * x1 +
    (1/3 : ℝ) * x0^2 * x2 +
    (1/9 : ℝ) * x0^2 * x3 +
    (4/9 : ℝ) * x0 * x1^2 +
    (1/3 : ℝ) * x0 * x1 * x2 +
    (4/9 : ℝ) * x0 * x1 * x3 +
    (2/3 : ℝ) * x0 * x2 * x3 +
    (1/9 : ℝ) * x0 * x3^2 +
    (8/27 : ℝ) * x1^3 +
    (1/3 : ℝ) * x1^2 * x2 +
    (4/9 : ℝ) * x1^2 * x3 +
    (4/3 : ℝ) * x1 * x2 * x3 +
    (2/9 : ℝ) * x1 * x3^2 +
    (1 : ℝ) * x2^2 * x3 +
    (1/3 : ℝ) * x2 * x3^2 +
    (1/27 : ℝ) * x3^3

theorem checkRootLL (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fRootLL x0 x1 x2 x3 ∨ 0 ≤ gRootLL x0 x1 x2 x3 := by
  left
  unfold fRootLL
  positivity

def fRootLR (x0 x1 x2 x3 : ℝ) :=
    (1/27 : ℝ) * x0^3 +
    (1/3 : ℝ) * x0^2 * x1 +
    (1/9 : ℝ) * x0^2 * x2 +
    (1/9 : ℝ) * x0^2 * x3 +
    (-1/3 : ℝ) * x0 * x1 * x2 +
    (2/3 : ℝ) * x0 * x1 * x3 +
    (1/9 : ℝ) * x0 * x2^2 +
    (2/9 : ℝ) * x0 * x2 * x3 +
    (1/9 : ℝ) * x0 * x3^2 +
    (1 : ℝ) * x1^2 * x3 +
    (1/3 : ℝ) * x1 * x2^2 +
    (2/3 : ℝ) * x1 * x2 * x3 +
    (1/3 : ℝ) * x1 * x3^2 +
    (1/27 : ℝ) * x2^3 +
    (1/9 : ℝ) * x2^2 * x3 +
    (1/9 : ℝ) * x2 * x3^2 +
    (1/27 : ℝ) * x3^3

def gRootLR (x0 x1 x2 x3 : ℝ) :=
    (1/27 : ℝ) * x0^3 +
    (1/3 : ℝ) * x0^2 * x1 +
    (1/9 : ℝ) * x0^2 * x2 +
    (1/9 : ℝ) * x0^2 * x3 +
    (-1/3 : ℝ) * x0 * x1 * x2 +
    (2/3 : ℝ) * x0 * x1 * x3 +
    (1/9 : ℝ) * x0 * x2^2 +
    (2/9 : ℝ) * x0 * x2 * x3 +
    (1/9 : ℝ) * x0 * x3^2 +
    (1 : ℝ) * x1^2 * x3 +
    (1/3 : ℝ) * x1 * x2^2 +
    (2/3 : ℝ) * x1 * x2 * x3 +
    (1/3 : ℝ) * x1 * x3^2 +
    (1/27 : ℝ) * x2^3 +
    (1/9 : ℝ) * x2^2 * x3 +
    (1/9 : ℝ) * x2 * x3^2 +
    (1/27 : ℝ) * x3^3

def fRootLRL (x0 x1 x2 x3 : ℝ) :=
    (1/27 : ℝ) * x0^3 +
    (1/3 : ℝ) * x0^2 * x1 +
    (2/9 : ℝ) * x0^2 * x2 +
    (1/9 : ℝ) * x0^2 * x3 +
    (1/3 : ℝ) * x0 * x1 * x2 +
    (2/3 : ℝ) * x0 * x1 * x3 +
    (4/9 : ℝ) * x0 * x2^2 +
    (4/9 : ℝ) * x0 * x2 * x3 +
    (1/9 : ℝ) * x0 * x3^2 +
    (1 : ℝ) * x1^2 * x3 +
    (1/3 : ℝ) * x1 * x2^2 +
    (4/3 : ℝ) * x1 * x2 * x3 +
    (1/3 : ℝ) * x1 * x3^2 +
    (8/27 : ℝ) * x2^3 +
    (4/9 : ℝ) * x2^2 * x3 +
    (2/9 : ℝ) * x2 * x3^2 +
    (1/27 : ℝ) * x3^3

def gRootLRL (x0 x1 x2 x3 : ℝ) :=
    (1/27 : ℝ) * x0^3 +
    (1/3 : ℝ) * x0^2 * x1 +
    (2/9 : ℝ) * x0^2 * x2 +
    (1/9 : ℝ) * x0^2 * x3 +
    (1/3 : ℝ) * x0 * x1 * x2 +
    (2/3 : ℝ) * x0 * x1 * x3 +
    (4/9 : ℝ) * x0 * x2^2 +
    (4/9 : ℝ) * x0 * x2 * x3 +
    (1/9 : ℝ) * x0 * x3^2 +
    (1 : ℝ) * x1^2 * x3 +
    (1/3 : ℝ) * x1 * x2^2 +
    (4/3 : ℝ) * x1 * x2 * x3 +
    (1/3 : ℝ) * x1 * x3^2 +
    (8/27 : ℝ) * x2^3 +
    (4/9 : ℝ) * x2^2 * x3 +
    (2/9 : ℝ) * x2 * x3^2 +
    (1/27 : ℝ) * x3^3

theorem checkRootLRL (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fRootLRL x0 x1 x2 x3 ∨ 0 ≤ gRootLRL x0 x1 x2 x3 := by
  left
  unfold fRootLRL
  positivity

def fRootLRR (x0 x1 x2 x3 : ℝ) :=
    (8/27 : ℝ) * x0^3 +
    (1/3 : ℝ) * x0^2 * x1 +
    (4/9 : ℝ) * x0^2 * x2 +
    (4/9 : ℝ) * x0^2 * x3 +
    (1/3 : ℝ) * x0 * x1 * x2 +
    (4/3 : ℝ) * x0 * x1 * x3 +
    (2/9 : ℝ) * x0 * x2^2 +
    (4/9 : ℝ) * x0 * x2 * x3 +
    (2/9 : ℝ) * x0 * x3^2 +
    (1 : ℝ) * x1^2 * x3 +
    (1/3 : ℝ) * x1 * x2^2 +
    (2/3 : ℝ) * x1 * x2 * x3 +
    (1/3 : ℝ) * x1 * x3^2 +
    (1/27 : ℝ) * x2^3 +
    (1/9 : ℝ) * x2^2 * x3 +
    (1/9 : ℝ) * x2 * x3^2 +
    (1/27 : ℝ) * x3^3

def gRootLRR (x0 x1 x2 x3 : ℝ) :=
    (8/27 : ℝ) * x0^3 +
    (1/3 : ℝ) * x0^2 * x1 +
    (4/9 : ℝ) * x0^2 * x2 +
    (4/9 : ℝ) * x0^2 * x3 +
    (1/3 : ℝ) * x0 * x1 * x2 +
    (4/3 : ℝ) * x0 * x1 * x3 +
    (2/9 : ℝ) * x0 * x2^2 +
    (4/9 : ℝ) * x0 * x2 * x3 +
    (2/9 : ℝ) * x0 * x3^2 +
    (1 : ℝ) * x1^2 * x3 +
    (1/3 : ℝ) * x1 * x2^2 +
    (2/3 : ℝ) * x1 * x2 * x3 +
    (1/3 : ℝ) * x1 * x3^2 +
    (1/27 : ℝ) * x2^3 +
    (1/9 : ℝ) * x2^2 * x3 +
    (1/9 : ℝ) * x2 * x3^2 +
    (1/27 : ℝ) * x3^3

theorem checkRootLRR (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fRootLRR x0 x1 x2 x3 ∨ 0 ≤ gRootLRR x0 x1 x2 x3 := by
  left
  unfold fRootLRR
  positivity

theorem checkRootLR (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fRootLR x0 x1 x2 x3 ∨ 0 ≤ gRootLR x0 x1 x2 x3 := by
  rcases le_total (1*x2) (1*x0) with cut | cut
  · have feq : fRootLR x0 x1 x2 x3 = fRootLRL (x0-1*(x2/1)) x1 (x2/1) x3 := by
      unfold fRootLR fRootLRL
      ring
    have geq : gRootLR x0 x1 x2 x3 = gRootLRL (x0-1*(x2/1)) x1 (x2/1) x3 := by
      unfold gRootLR gRootLRL
      ring
    rw [feq, geq]
    apply checkRootLRL <;> linarith
  · have feq : fRootLR x0 x1 x2 x3 = fRootLRR (x0/1) x1 (x2-1*(x0/1)) x3 := by
      unfold fRootLR fRootLRR
      ring
    have geq : gRootLR x0 x1 x2 x3 = gRootLRR (x0/1) x1 (x2-1*(x0/1)) x3 := by
      unfold gRootLR gRootLRR
      ring
    rw [feq, geq]
    apply checkRootLRR <;> linarith

theorem checkRootL (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fRootL x0 x1 x2 x3 ∨ 0 ≤ gRootL x0 x1 x2 x3 := by
  rcases le_total (1*x2) (1*x1) with cut | cut
  · have feq : fRootL x0 x1 x2 x3 = fRootLL x0 (x1-1*(x2/1)) (x2/1) x3 := by
      unfold fRootL fRootLL
      ring
    have geq : gRootL x0 x1 x2 x3 = gRootLL x0 (x1-1*(x2/1)) (x2/1) x3 := by
      unfold gRootL gRootLL
      ring
    rw [feq, geq]
    apply checkRootLL <;> linarith
  · have feq : fRootL x0 x1 x2 x3 = fRootLR x0 (x1/1) (x2-1*(x1/1)) x3 := by
      unfold fRootL fRootLR
      ring
    have geq : gRootL x0 x1 x2 x3 = gRootLR x0 (x1/1) (x2-1*(x1/1)) x3 := by
      unfold gRootL gRootLR
      ring
    rw [feq, geq]
    apply checkRootLR <;> linarith

def fRootR (x0 x1 x2 x3 : ℝ) :=
    (8/27 : ℝ) * x0^3 +
    (4/9 : ℝ) * x0^2 * x1 +
    (-5/9 : ℝ) * x0^2 * x2 +
    (4/9 : ℝ) * x0^2 * x3 +
    (2/9 : ℝ) * x0 * x1^2 +
    (-5/9 : ℝ) * x0 * x1 * x2 +
    (4/9 : ℝ) * x0 * x1 * x3 +
    (2/9 : ℝ) * x0 * x2^2 +
    (4/9 : ℝ) * x0 * x2 * x3 +
    (2/9 : ℝ) * x0 * x3^2 +
    (1/27 : ℝ) * x1^3 +
    (1/9 : ℝ) * x1^2 * x2 +
    (1/9 : ℝ) * x1^2 * x3 +
    (1/9 : ℝ) * x1 * x2^2 +
    (2/9 : ℝ) * x1 * x2 * x3 +
    (1/9 : ℝ) * x1 * x3^2 +
    (1/27 : ℝ) * x2^3 +
    (1/9 : ℝ) * x2^2 * x3 +
    (1/9 : ℝ) * x2 * x3^2 +
    (1/27 : ℝ) * x3^3

def gRootR (x0 x1 x2 x3 : ℝ) :=
    (8/27 : ℝ) * x0^3 +
    (4/9 : ℝ) * x0^2 * x1 +
    (-5/9 : ℝ) * x0^2 * x2 +
    (4/9 : ℝ) * x0^2 * x3 +
    (2/9 : ℝ) * x0 * x1^2 +
    (-5/9 : ℝ) * x0 * x1 * x2 +
    (4/9 : ℝ) * x0 * x1 * x3 +
    (2/9 : ℝ) * x0 * x2^2 +
    (4/9 : ℝ) * x0 * x2 * x3 +
    (2/9 : ℝ) * x0 * x3^2 +
    (1/27 : ℝ) * x1^3 +
    (1/9 : ℝ) * x1^2 * x2 +
    (1/9 : ℝ) * x1^2 * x3 +
    (1/9 : ℝ) * x1 * x2^2 +
    (2/9 : ℝ) * x1 * x2 * x3 +
    (1/9 : ℝ) * x1 * x3^2 +
    (1/27 : ℝ) * x2^3 +
    (1/9 : ℝ) * x2^2 * x3 +
    (1/9 : ℝ) * x2 * x3^2 +
    (1/27 : ℝ) * x3^3

def fRootRL (x0 x1 x2 x3 : ℝ) :=
    (8/27 : ℝ) * x0^3 +
    (4/9 : ℝ) * x0^2 * x1 +
    (1/3 : ℝ) * x0^2 * x2 +
    (4/9 : ℝ) * x0^2 * x3 +
    (2/9 : ℝ) * x0 * x1^2 +
    (1/3 : ℝ) * x0 * x1 * x2 +
    (4/9 : ℝ) * x0 * x1 * x3 +
    (4/3 : ℝ) * x0 * x2 * x3 +
    (2/9 : ℝ) * x0 * x3^2 +
    (1/27 : ℝ) * x1^3 +
    (1/3 : ℝ) * x1^2 * x2 +
    (1/9 : ℝ) * x1^2 * x3 +
    (2/3 : ℝ) * x1 * x2 * x3 +
    (1/9 : ℝ) * x1 * x3^2 +
    (1 : ℝ) * x2^2 * x3 +
    (1/3 : ℝ) * x2 * x3^2 +
    (1/27 : ℝ) * x3^3

def gRootRL (x0 x1 x2 x3 : ℝ) :=
    (8/27 : ℝ) * x0^3 +
    (4/9 : ℝ) * x0^2 * x1 +
    (1/3 : ℝ) * x0^2 * x2 +
    (4/9 : ℝ) * x0^2 * x3 +
    (2/9 : ℝ) * x0 * x1^2 +
    (1/3 : ℝ) * x0 * x1 * x2 +
    (4/9 : ℝ) * x0 * x1 * x3 +
    (4/3 : ℝ) * x0 * x2 * x3 +
    (2/9 : ℝ) * x0 * x3^2 +
    (1/27 : ℝ) * x1^3 +
    (1/3 : ℝ) * x1^2 * x2 +
    (1/9 : ℝ) * x1^2 * x3 +
    (2/3 : ℝ) * x1 * x2 * x3 +
    (1/9 : ℝ) * x1 * x3^2 +
    (1 : ℝ) * x2^2 * x3 +
    (1/3 : ℝ) * x2 * x3^2 +
    (1/27 : ℝ) * x3^3

theorem checkRootRL (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fRootRL x0 x1 x2 x3 ∨ 0 ≤ gRootRL x0 x1 x2 x3 := by
  left
  unfold fRootRL
  positivity

def fRootRR (x0 x1 x2 x3 : ℝ) :=
    (1 : ℝ) * x0^2 * x3 +
    (1/3 : ℝ) * x0 * x1^2 +
    (-1/3 : ℝ) * x0 * x1 * x2 +
    (2/3 : ℝ) * x0 * x1 * x3 +
    (1/3 : ℝ) * x0 * x2^2 +
    (2/3 : ℝ) * x0 * x2 * x3 +
    (1/3 : ℝ) * x0 * x3^2 +
    (1/27 : ℝ) * x1^3 +
    (1/9 : ℝ) * x1^2 * x2 +
    (1/9 : ℝ) * x1^2 * x3 +
    (1/9 : ℝ) * x1 * x2^2 +
    (2/9 : ℝ) * x1 * x2 * x3 +
    (1/9 : ℝ) * x1 * x3^2 +
    (1/27 : ℝ) * x2^3 +
    (1/9 : ℝ) * x2^2 * x3 +
    (1/9 : ℝ) * x2 * x3^2 +
    (1/27 : ℝ) * x3^3

def gRootRR (x0 x1 x2 x3 : ℝ) :=
    (1 : ℝ) * x0^2 * x3 +
    (1/3 : ℝ) * x0 * x1^2 +
    (-1/3 : ℝ) * x0 * x1 * x2 +
    (2/3 : ℝ) * x0 * x1 * x3 +
    (1/3 : ℝ) * x0 * x2^2 +
    (2/3 : ℝ) * x0 * x2 * x3 +
    (1/3 : ℝ) * x0 * x3^2 +
    (1/27 : ℝ) * x1^3 +
    (1/9 : ℝ) * x1^2 * x2 +
    (1/9 : ℝ) * x1^2 * x3 +
    (1/9 : ℝ) * x1 * x2^2 +
    (2/9 : ℝ) * x1 * x2 * x3 +
    (1/9 : ℝ) * x1 * x3^2 +
    (1/27 : ℝ) * x2^3 +
    (1/9 : ℝ) * x2^2 * x3 +
    (1/9 : ℝ) * x2 * x3^2 +
    (1/27 : ℝ) * x3^3

def fRootRRL (x0 x1 x2 x3 : ℝ) :=
    (1 : ℝ) * x0^2 * x3 +
    (1/3 : ℝ) * x0 * x1^2 +
    (1/3 : ℝ) * x0 * x1 * x2 +
    (2/3 : ℝ) * x0 * x1 * x3 +
    (1/3 : ℝ) * x0 * x2^2 +
    (4/3 : ℝ) * x0 * x2 * x3 +
    (1/3 : ℝ) * x0 * x3^2 +
    (1/27 : ℝ) * x1^3 +
    (2/9 : ℝ) * x1^2 * x2 +
    (1/9 : ℝ) * x1^2 * x3 +
    (4/9 : ℝ) * x1 * x2^2 +
    (4/9 : ℝ) * x1 * x2 * x3 +
    (1/9 : ℝ) * x1 * x3^2 +
    (8/27 : ℝ) * x2^3 +
    (4/9 : ℝ) * x2^2 * x3 +
    (2/9 : ℝ) * x2 * x3^2 +
    (1/27 : ℝ) * x3^3

def gRootRRL (x0 x1 x2 x3 : ℝ) :=
    (1 : ℝ) * x0^2 * x3 +
    (1/3 : ℝ) * x0 * x1^2 +
    (1/3 : ℝ) * x0 * x1 * x2 +
    (2/3 : ℝ) * x0 * x1 * x3 +
    (1/3 : ℝ) * x0 * x2^2 +
    (4/3 : ℝ) * x0 * x2 * x3 +
    (1/3 : ℝ) * x0 * x3^2 +
    (1/27 : ℝ) * x1^3 +
    (2/9 : ℝ) * x1^2 * x2 +
    (1/9 : ℝ) * x1^2 * x3 +
    (4/9 : ℝ) * x1 * x2^2 +
    (4/9 : ℝ) * x1 * x2 * x3 +
    (1/9 : ℝ) * x1 * x3^2 +
    (8/27 : ℝ) * x2^3 +
    (4/9 : ℝ) * x2^2 * x3 +
    (2/9 : ℝ) * x2 * x3^2 +
    (1/27 : ℝ) * x3^3

theorem checkRootRRL (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fRootRRL x0 x1 x2 x3 ∨ 0 ≤ gRootRRL x0 x1 x2 x3 := by
  left
  unfold fRootRRL
  positivity

def fRootRRR (x0 x1 x2 x3 : ℝ) :=
    (1 : ℝ) * x0^2 * x3 +
    (1/3 : ℝ) * x0 * x1^2 +
    (1/3 : ℝ) * x0 * x1 * x2 +
    (4/3 : ℝ) * x0 * x1 * x3 +
    (1/3 : ℝ) * x0 * x2^2 +
    (2/3 : ℝ) * x0 * x2 * x3 +
    (1/3 : ℝ) * x0 * x3^2 +
    (8/27 : ℝ) * x1^3 +
    (4/9 : ℝ) * x1^2 * x2 +
    (4/9 : ℝ) * x1^2 * x3 +
    (2/9 : ℝ) * x1 * x2^2 +
    (4/9 : ℝ) * x1 * x2 * x3 +
    (2/9 : ℝ) * x1 * x3^2 +
    (1/27 : ℝ) * x2^3 +
    (1/9 : ℝ) * x2^2 * x3 +
    (1/9 : ℝ) * x2 * x3^2 +
    (1/27 : ℝ) * x3^3

def gRootRRR (x0 x1 x2 x3 : ℝ) :=
    (1 : ℝ) * x0^2 * x3 +
    (1/3 : ℝ) * x0 * x1^2 +
    (1/3 : ℝ) * x0 * x1 * x2 +
    (4/3 : ℝ) * x0 * x1 * x3 +
    (1/3 : ℝ) * x0 * x2^2 +
    (2/3 : ℝ) * x0 * x2 * x3 +
    (1/3 : ℝ) * x0 * x3^2 +
    (8/27 : ℝ) * x1^3 +
    (4/9 : ℝ) * x1^2 * x2 +
    (4/9 : ℝ) * x1^2 * x3 +
    (2/9 : ℝ) * x1 * x2^2 +
    (4/9 : ℝ) * x1 * x2 * x3 +
    (2/9 : ℝ) * x1 * x3^2 +
    (1/27 : ℝ) * x2^3 +
    (1/9 : ℝ) * x2^2 * x3 +
    (1/9 : ℝ) * x2 * x3^2 +
    (1/27 : ℝ) * x3^3

theorem checkRootRRR (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fRootRRR x0 x1 x2 x3 ∨ 0 ≤ gRootRRR x0 x1 x2 x3 := by
  left
  unfold fRootRRR
  positivity

theorem checkRootRR (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fRootRR x0 x1 x2 x3 ∨ 0 ≤ gRootRR x0 x1 x2 x3 := by
  rcases le_total (1*x2) (1*x1) with cut | cut
  · have feq : fRootRR x0 x1 x2 x3 = fRootRRL x0 (x1-1*(x2/1)) (x2/1) x3 := by
      unfold fRootRR fRootRRL
      ring
    have geq : gRootRR x0 x1 x2 x3 = gRootRRL x0 (x1-1*(x2/1)) (x2/1) x3 := by
      unfold gRootRR gRootRRL
      ring
    rw [feq, geq]
    apply checkRootRRL <;> linarith
  · have feq : fRootRR x0 x1 x2 x3 = fRootRRR x0 (x1/1) (x2-1*(x1/1)) x3 := by
      unfold fRootRR fRootRRR
      ring
    have geq : gRootRR x0 x1 x2 x3 = gRootRRR x0 (x1/1) (x2-1*(x1/1)) x3 := by
      unfold gRootRR gRootRRR
      ring
    rw [feq, geq]
    apply checkRootRRR <;> linarith

theorem checkRootR (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fRootR x0 x1 x2 x3 ∨ 0 ≤ gRootR x0 x1 x2 x3 := by
  rcases le_total (1*x2) (1*x0) with cut | cut
  · have feq : fRootR x0 x1 x2 x3 = fRootRL (x0-1*(x2/1)) x1 (x2/1) x3 := by
      unfold fRootR fRootRL
      ring
    have geq : gRootR x0 x1 x2 x3 = gRootRL (x0-1*(x2/1)) x1 (x2/1) x3 := by
      unfold gRootR gRootRL
      ring
    rw [feq, geq]
    apply checkRootRL <;> linarith
  · have feq : fRootR x0 x1 x2 x3 = fRootRR (x0/1) x1 (x2-1*(x0/1)) x3 := by
      unfold fRootR fRootRR
      ring
    have geq : gRootR x0 x1 x2 x3 = gRootRR (x0/1) x1 (x2-1*(x0/1)) x3 := by
      unfold gRootR gRootRR
      ring
    rw [feq, geq]
    apply checkRootRR <;> linarith

theorem checkRoot (x0 x1 x2 x3 : ℝ) (h0 : 0 ≤ x0) (h1 : 0 ≤ x1) (h2 : 0 ≤ x2) (h3 : 0 ≤ x3) :
    0 ≤ fRoot x0 x1 x2 x3 ∨ 0 ≤ gRoot x0 x1 x2 x3 := by
  rcases le_total (1*x1) (1*x0) with cut | cut
  · have feq : fRoot x0 x1 x2 x3 = fRootL (x0-1*(x1/1)) (x1/1) x2 x3 := by
      unfold fRoot fRootL
      ring
    have geq : gRoot x0 x1 x2 x3 = gRootL (x0-1*(x1/1)) (x1/1) x2 x3 := by
      unfold gRoot gRootL
      ring
    rw [feq, geq]
    apply checkRootL <;> linarith
  · have feq : fRoot x0 x1 x2 x3 = fRootR (x0/1) (x1-1*(x0/1)) x2 x3 := by
      unfold fRoot fRootR
      ring
    have geq : gRoot x0 x1 x2 x3 = gRootR (x0/1) (x1-1*(x0/1)) x2 x3 := by
      unfold gRoot gRootR
      ring
    rw [feq, geq]
    apply checkRootR <;> linarith

theorem lower : Holds (3 : ℝ) := by
  intro x0 x1 x2 e h0 h1 h2 he hf hg
  by_contra! bad
  let r := (3 : ℝ)*e-((0 : ℝ)*e+((1 : ℝ)*x0 + (1 : ℝ)*x1 + (1 : ℝ)*x2))
  have hr : 0 ≤ r := by unfold r; linarith
  have ok := checkRoot x0 x1 x2 r h0 h1 h2 hr
  have feq : fRoot x0 x1 x2 r = rawF x0 x1 x2 e := by
    unfold fRoot r rawF
    ring
  have geq : gRoot x0 x1 x2 r = rawG x0 x1 x2 e := by
    unfold gRoot r rawG
    ring
  rw [feq,geq] at ok
  exact ok.elim (not_le.mpr hf) (not_le.mpr hg)

theorem sharp : ∀ m : ℝ, (3 : ℝ)<m → ¬ Holds m := by
  intro m gt hm
  let t := (m-(3 : ℝ))/((3 : ℝ)-(0 : ℝ))
  have ht : 0<t := div_pos (sub_pos.mpr gt) (by norm_num)
  have hf : rawF (1*(1+t)) (1*(1+t)) (1*(1+t)) (1 : ℝ) < 0 := by
    rw [show rawF (1*(1+t)) (1*(1+t)) (1*(1+t)) (1 : ℝ) = -((3 : ℝ)*t^1 + (3 : ℝ)*t^2 + (1 : ℝ)*t^3) by
      unfold rawF
      ring]
    exact neg_neg_of_pos (by positivity)
  have hg : rawG (1*(1+t)) (1*(1+t)) (1*(1+t)) (1 : ℝ) < 0 := by
    rw [show rawG (1*(1+t)) (1*(1+t)) (1*(1+t)) (1 : ℝ) = -((3 : ℝ)*t^1 + (3 : ℝ)*t^2 + (1 : ℝ)*t^3) by
      unfold rawG
      ring]
    exact neg_neg_of_pos (by positivity)
  have bad := hm (1*(1+t)) (1*(1+t)) (1*(1+t)) (1 : ℝ) (by positivity) (by positivity) (by positivity) (by positivity) hf hg
  unfold t at bad
  linarith

theorem upper : ¬ Holds (151/50 : ℝ) := by
  intro hm
  have hf : rawF (1 : ℝ) (1 : ℝ) (1 : ℝ) (150/151 : ℝ) < 0 := by norm_num [rawF]
  have hg : rawG (1 : ℝ) (1 : ℝ) (1 : ℝ) (150/151 : ℝ) < 0 := by norm_num [rawG]
  have bad := hm (1 : ℝ) (1 : ℝ) (1 : ℝ) (150/151 : ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hf hg
  norm_num at bad

theorem constraints :
    (Holds (3 : ℝ)) ∧
    (∀ m : ℝ, (3 : ℝ)<m → ¬ Holds m) ∧
    (¬ Holds (151/50 : ℝ)) :=
  ⟨lower, sharp, upper⟩

end Generated

#print axioms Generated.constraints
#print axioms PlaneContraction.square
#print axioms PlaneContraction.derivs
#print axioms PlaneContraction.volEq
#print axioms PlaneContraction.blockEq
#print axioms PlaneContraction.periods
#print axioms PlaneContraction.compareBlock
#print axioms PlaneContraction.sumBound
#print axioms PlaneContraction.commute
#print axioms PlaneContraction.energy
#print axioms PlaneContraction.shiftEnergy
#print axioms PlaneContraction.majorant
#print axioms PlaneContraction.zero
#print axioms PlaneContraction.derivative
#print axioms PlaneContraction.tangent
#print axioms PlaneContraction.complete
#print axioms PlaneContraction.discriminant
#print axioms PlaneContraction.matrix
#print axioms PlaneContraction.identity
#print axioms PlaneContraction.restriction
#print axioms PlaneContraction.sum_eq
#print axioms PlaneContraction.small
#print axioms PlaneContraction.coupled
#print axioms PlaneContraction.variation
#print axioms PlaneContraction.compare
#print axioms PlaneContraction.stress
#print axioms PlaneContraction.secondBound
#print axioms PlaneContraction.strict
#print axioms PlaneContraction.paired
#print axioms PlaneContraction.sliceState
#print axioms PlaneLimit.condition
#print axioms PlaneLimit.result
#print axioms PlaneLimit.restricted
#print axioms PlaneLimit.fromSlice
#print axioms PlaneLimit.fromSign
#print axioms Ratio.lower
#print axioms Ratio.both
#print axioms Ratio.reduced
#print axioms Ratio.fromSlice
#print axioms Ratio.fromSign
#print axioms Ratio.monotone
#print axioms Ratio.pathOutside
