-- Exact claims about the compiled inequalities over real coefficients.
-- Physical assumptions, the data and construction of the matrix are external.
import PhysicsCAS
import PhysicsCAS.Transfer
open Layered

namespace Generated
set_option maxHeartbeats 14000000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ z0 z1 z2 z3 z4 z5 z6 : ℝ, (-1 : ℝ) * z1 + (1 : ℝ) * z6 = 0 → (-1 : ℝ) * z1 + (1 : ℝ) * z4 = 0 → (-1 : ℝ) * z0 + (1 : ℝ) * z5 = 0 → (3 : ℝ) * z0 + (9 : ℝ) * z1 = 0 → (1 : ℝ) * z4 + (1 : ℝ) * z5 + (2 : ℝ) * z6 = 0

private theorem check0 : claim0 := by
  unfold claim0
  intro z0 z1 z2 z3 z4 z5 z6 h0 h1 h2 h4
  linear_combination (2 : ℝ) * h0 + (1 : ℝ) * h1 + (1 : ℝ) * h2 + (1/3 : ℝ) * h4

def claim1 : Prop :=
  ∀ z0 : ℝ, (6 : ℝ) * ((1/3 : ℝ) * z0)^1 + (-3 : ℝ) * ((1/3 : ℝ) * z0)^1 + (-3 : ℝ) * ((1/3 : ℝ) * z0)^1 = 0 ∧
  (3 : ℝ) * ((-1 : ℝ) * z0)^1 + (9 : ℝ) * ((1/3 : ℝ) * z0)^1 = 0 ∧
  (54 : ℝ) * ((-1 : ℝ) * z0)^1 + (18 : ℝ) * ((1/3 : ℝ) * z0)^1 + (-36 : ℝ) * ((1/3 : ℝ) * z0)^1 + (-108 : ℝ) * ((-1 : ℝ) * z0)^1 + (-144 : ℝ) * ((1/3 : ℝ) * z0)^1 = 0 ∧
  (6 : ℝ) * ((-1 : ℝ) * z0)^1 + (18 : ℝ) * ((1/3 : ℝ) * z0)^1 + (-2 : ℝ) * ((-1 : ℝ) * z0)^1 + (-1 : ℝ) * ((-1 : ℝ) * z0)^1 + (-9 : ℝ) * ((1/3 : ℝ) * z0)^1 + (-3 : ℝ) * ((-1 : ℝ) * z0)^1 + (-9 : ℝ) * ((1/3 : ℝ) * z0)^1 = 0 ∧
  (-18 : ℝ) * ((-1 : ℝ) * z0)^2 + (18 : ℝ) * ((1/3 : ℝ) * z0)^2 + (18 : ℝ) * ((1/3 : ℝ) * z0)^2 + (18 : ℝ) * ((-1 : ℝ) * z0)^2 + (-36 : ℝ) * ((1/3 : ℝ) * z0)^2 = 0 ∧
  (6 : ℝ) * ((-1 : ℝ) * z0)^3 + (18 : ℝ) * ((1/3 : ℝ) * z0)^3 + (-2 : ℝ) * ((-1 : ℝ) * z0)^3 + (-1 : ℝ) * ((-1 : ℝ) * z0)^3 + (-9 : ℝ) * ((1/3 : ℝ) * z0)^3 + (-3 : ℝ) * ((-1 : ℝ) * z0)^3 + (-9 : ℝ) * ((1/3 : ℝ) * z0)^3 = 0 ∧
  (-1 : ℝ) * ((1/3 : ℝ) * z0)^1 + (1 : ℝ) * ((1/3 : ℝ) * z0)^1 = 0 ∧
  (-1 : ℝ) * ((1/3 : ℝ) * z0)^1 + (1 : ℝ) * ((1/3 : ℝ) * z0)^1 = 0 ∧
  (-1 : ℝ) * ((-1 : ℝ) * z0)^1 + (1 : ℝ) * ((-1 : ℝ) * z0)^1 = 0 ∧
  (-1 : ℝ) * ((-1 : ℝ) * z0)^1 + (1 : ℝ) * ((-1 : ℝ) * z0)^1 = 0 ∧
  (-1 : ℝ) * ((-1 : ℝ) * z0)^1 + (1 : ℝ) * ((-1 : ℝ) * z0)^1 = 0 ∧
  (1 : ℝ) * ((1/3 : ℝ) * z0)^1 + (1 : ℝ) * ((-1 : ℝ) * z0)^1 + (2 : ℝ) * ((1/3 : ℝ) * z0)^1 = (0 : ℝ) ∧
  (2 : ℝ) * ((1/3 : ℝ) * z0)^1 + (1 : ℝ) * ((1/3 : ℝ) * z0)^1 = (1 : ℝ) * z0

private theorem check1 : claim1 := by
  unfold claim1
  intro z0
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

def claim2 : Prop :=
  ∀ z0 : ℝ, (6 : ℝ) * ((1/3 : ℝ) * z0)^1 + (-3 : ℝ) * ((1/3 : ℝ) * z0)^1 + (-3 : ℝ) * ((1/3 : ℝ) * z0)^1 = 0 ∧
  (3 : ℝ) * ((-1 : ℝ) * z0)^1 + (9 : ℝ) * ((1/3 : ℝ) * z0)^1 = 0 ∧
  (54 : ℝ) * ((-1 : ℝ) * z0)^1 + (18 : ℝ) * ((1/3 : ℝ) * z0)^1 + (-36 : ℝ) * ((1/3 : ℝ) * z0)^1 + (-108 : ℝ) * ((-1 : ℝ) * z0)^1 + (-144 : ℝ) * ((1/3 : ℝ) * z0)^1 = 0 ∧
  (6 : ℝ) * ((-1 : ℝ) * z0)^1 + (18 : ℝ) * ((1/3 : ℝ) * z0)^1 + (-2 : ℝ) * ((-4 : ℝ) * z0)^1 + (-1 : ℝ) * ((5 : ℝ) * z0)^1 + (-9 : ℝ) * ((1/3 : ℝ) * z0)^1 + (-3 : ℝ) * ((-1 : ℝ) * z0)^1 + (-9 : ℝ) * ((1/3 : ℝ) * z0)^1 = 0 ∧
  (-18 : ℝ) * ((-1 : ℝ) * z0)^2 + (18 : ℝ) * ((1/3 : ℝ) * z0)^2 + (18 : ℝ) * ((1/3 : ℝ) * z0)^2 + (18 : ℝ) * ((-1 : ℝ) * z0)^2 + (-36 : ℝ) * ((1/3 : ℝ) * z0)^2 = 0 ∧
  (6 : ℝ) * ((-1 : ℝ) * z0)^3 + (18 : ℝ) * ((1/3 : ℝ) * z0)^3 + (-2 : ℝ) * ((-4 : ℝ) * z0)^3 + (-1 : ℝ) * ((5 : ℝ) * z0)^3 + (-9 : ℝ) * ((1/3 : ℝ) * z0)^3 + (-3 : ℝ) * ((-1 : ℝ) * z0)^3 + (-9 : ℝ) * ((1/3 : ℝ) * z0)^3 = 0 ∧
  (-1 : ℝ) * ((1/3 : ℝ) * z0)^1 + (1 : ℝ) * ((1/3 : ℝ) * z0)^1 = 0 ∧
  (-1 : ℝ) * ((1/3 : ℝ) * z0)^1 + (1 : ℝ) * ((1/3 : ℝ) * z0)^1 = 0 ∧
  (-1 : ℝ) * ((-1 : ℝ) * z0)^1 + (1 : ℝ) * ((-1 : ℝ) * z0)^1 = 0 ∧
  (-1 : ℝ) * ((-1 : ℝ) * z0)^1 + (1 : ℝ) * ((-4 : ℝ) * z0)^1 + (6 : ℝ) * ((1/3 : ℝ) * z0)^1 + (3 : ℝ) * ((1/3 : ℝ) * z0)^1 = 0 ∧
  (-1 : ℝ) * ((-1 : ℝ) * z0)^1 + (1 : ℝ) * ((5 : ℝ) * z0)^1 + (-12 : ℝ) * ((1/3 : ℝ) * z0)^1 + (-6 : ℝ) * ((1/3 : ℝ) * z0)^1 = 0 ∧
  (1 : ℝ) * ((1/3 : ℝ) * z0)^1 + (1 : ℝ) * ((-1 : ℝ) * z0)^1 + (2 : ℝ) * ((1/3 : ℝ) * z0)^1 = (0 : ℝ) ∧
  (2 : ℝ) * ((1/3 : ℝ) * z0)^1 + (1 : ℝ) * ((1/3 : ℝ) * z0)^1 = (1 : ℝ) * z0

private theorem check2 : claim2 := by
  unfold claim2
  intro z0
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

def claim3 : Prop :=
  (109/100 : ℝ) * (100/109 : ℝ) + (0 : ℝ) * (1/26 : ℝ) = (1 : ℝ) ∧
  (0 : ℝ) * (100/109 : ℝ) + (26 : ℝ) * (1/26 : ℝ) = (1 : ℝ) ∧
  ((1 : ℝ) * (100/109 : ℝ) + (1 : ℝ) * (1/26 : ℝ)) * (2 : ℝ) ≠ (0 : ℝ) * (0 : ℝ)

private theorem check3 : claim3 := by
  unfold claim3
  norm_num

def claim4 : Prop :=
  ∀ a b c f : ℝ,
  |Transfer.signal (Real.exp (-(200 : ℝ) * (1/500 : ℝ))) (Real.exp (-(200 : ℝ) * (1/30 : ℝ))) (Real.exp (-(200 : ℝ) * (1/150 : ℝ))) a b c f 0 - (-7/250 : ℝ)| ≤ (271/500 : ℝ) →
  |Transfer.signal (Real.exp (-(200 : ℝ) * (1/500 : ℝ))) (Real.exp (-(200 : ℝ) * (1/30 : ℝ))) (Real.exp (-(200 : ℝ) * (1/150 : ℝ))) a b c f 1 - (-13/250 : ℝ)| ≤ (73/250 : ℝ) →
  |Transfer.signal (Real.exp (-(200 : ℝ) * (1/500 : ℝ))) (Real.exp (-(200 : ℝ) * (1/30 : ℝ))) (Real.exp (-(200 : ℝ) * (1/150 : ℝ))) a b c f 2 - (23/200 : ℝ)| ≤ (141/500 : ℝ) →
  |Transfer.signal (Real.exp (-(200 : ℝ) * (1/500 : ℝ))) (Real.exp (-(200 : ℝ) * (1/30 : ℝ))) (Real.exp (-(200 : ℝ) * (1/150 : ℝ))) a b c f 3 - (-13/250 : ℝ)| ≤ (189/500 : ℝ) →
  |f| ≤ (105431/6250 : ℝ)

private theorem check4 : claim4 := by
  unfold claim4
  intro a b c f h0 h1 h2 h3
  have b0 : Box (Real.exp (-2/5 : ℝ)) (67032004603563/100000000000000 : ℝ) (16758001150891/25000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-2/5 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b1 : Box (Real.exp (-(200 : ℝ) * (1/500 : ℝ))) (67032004603563/100000000000000 : ℝ) (16758001150891/25000000000000 : ℝ) := by
    rw [show -(200 : ℝ) * (1/500 : ℝ) = (-2/5 : ℝ) by norm_num]
    exact b0
  have b2 : Box (Real.exp (-5/12 : ℝ)) (16481015755011/25000000000000 : ℝ) (13184812604009/20000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-5/12 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b3 := Box.double (l:=(43459820850707/100000000000000 : ℝ)) (u:=(43459820850709/100000000000000 : ℝ)) (y:=(-5/6 : ℝ)) b2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b4 := Box.double (l:=(3777512056751/20000000000000 : ℝ)) (u:=(9443780141879/50000000000000 : ℝ)) (y:=(-5/3 : ℝ)) b3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b5 := Box.double (l:=(891849833681/25000000000000 : ℝ)) (u:=(1783699667363/50000000000000 : ℝ)) (y:=(-10/3 : ℝ)) b4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b6 := Box.double (l:=(127263380133/100000000000000 : ℝ)) (u:=(25452676027/20000000000000 : ℝ)) (y:=(-20/3 : ℝ)) b5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b7 : Box (Real.exp (-(200 : ℝ) * (1/30 : ℝ))) (127263380133/100000000000000 : ℝ) (25452676027/20000000000000 : ℝ) := by
    rw [show -(200 : ℝ) * (1/30 : ℝ) = (-20/3 : ℝ) by norm_num]
    exact b6
  have b8 : Box (Real.exp (-1/3 : ℝ)) (35826565528689/50000000000000 : ℝ) (71653131057379/100000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-1/3 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b9 := Box.double (l:=(51341711903257/100000000000000 : ℝ)) (u:=(2567085595163/5000000000000 : ℝ)) (y:=(-2/3 : ℝ)) b8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b10 := Box.double (l:=(2635971381157/10000000000000 : ℝ)) (u:=(13179856905787/50000000000000 : ℝ)) (y:=(-4/3 : ℝ)) b9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b11 : Box (Real.exp (-(200 : ℝ) * (1/150 : ℝ))) (2635971381157/10000000000000 : ℝ) (13179856905787/50000000000000 : ℝ) := by
    rw [show -(200 : ℝ) * (1/150 : ℝ) = (-4/3 : ℝ) by norm_num]
    exact b10
  have b12 := Box.sub (l:=(40672290791989/100000000000000 : ℝ)) (u:=(20336145395997/50000000000000 : ℝ)) b1 b11 (by norm_num) (by norm_num)
  have b13 := Box.sub (l:=(5246490086287/20000000000000 : ℝ)) (u:=(26232450431441/100000000000000 : ℝ)) b11 b7 (by norm_num) (by norm_num)
  have b14 := Box.mul (l:=(10669338521337/100000000000000 : ℝ)) (u:=(5334669260671/50000000000000 : ℝ)) b12 b13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b15 := Box.sub (l:=(36820143094213/50000000000000 : ℝ)) (u:=(7364028618843/10000000000000 : ℝ)) (Box.exactVal (1 : ℝ)) b11 (by norm_num) (by norm_num)
  have b16 := Box.mul (l:=(1964232855381/25000000000000 : ℝ)) (u:=(7856931421529/100000000000000 : ℝ)) b14 b15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b17 := Box.mul (l:=(85307194829/100000000000000 : ℝ)) (u:=(85307194831/100000000000000 : ℝ)) b1 b7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b18 := Box.add (l:=(4197454248981/6250000000000 : ℝ)) (u:=(67159267983699/100000000000000 : ℝ)) b1 b7 (by norm_num) (by norm_num)
  have b19 := Box.sub (l:=(-85307194831/100000000000000 : ℝ)) (u:=(-85307194829/100000000000000 : ℝ)) (Box.exactVal (0 : ℝ)) b17 (by norm_num) (by norm_num)
  have b20 := Box.add (l:=(2689783007141/4000000000000 : ℝ)) (u:=(6724457517853/10000000000000 : ℝ)) b18 b17 (by norm_num) (by norm_num)
  have b21 := Box.add (l:=(10447454248981/6250000000000 : ℝ)) (u:=(167159267983699/100000000000000 : ℝ)) (Box.exactVal (1 : ℝ)) b18 (by norm_num) (by norm_num)
  have b22 := Box.sub (l:=(-167159267983699/100000000000000 : ℝ)) (u:=(-10447454248981/6250000000000 : ℝ)) (Box.exactVal (0 : ℝ)) b21 (by norm_num) (by norm_num)
  have b23 := Box.times (l:=(-85307194831/100000000000000 : ℝ)) (u:=(-85307194829/100000000000000 : ℝ)) b19 (1 : ℝ) (by norm_num) (by norm_num)
  have b24 := Box.absNeg (l:=(85307194829/100000000000000 : ℝ)) (u:=(85307194831/100000000000000 : ℝ)) b23 (by norm_num) (by norm_num) (by norm_num)
  have b25 := Box.times (l:=(477720291/20000000000000 : ℝ)) (u:=(149287591/6250000000000 : ℝ)) b23 (-7/250 : ℝ) (by norm_num) (by norm_num)
  have b26 := Box.times (l:=(46236499597/100000000000000 : ℝ)) (u:=(46236499599/100000000000000 : ℝ)) b24 (271/500 : ℝ) (by norm_num) (by norm_num)
  have b27 := Box.add (l:=(12156275263/25000000000000 : ℝ)) (u:=(9725020211/20000000000000 : ℝ)) b25 b26 (by norm_num) (by norm_num)
  have b28 := Box.times (l:=(2689783007141/4000000000000 : ℝ)) (u:=(6724457517853/10000000000000 : ℝ)) b20 (1 : ℝ) (by norm_num) (by norm_num)
  have b29 := Box.times (l:=(-874179477321/25000000000000 : ℝ)) (u:=(-3496717909283/100000000000000 : ℝ)) b28 (-13/250 : ℝ) (by norm_num) (by norm_num)
  have b30 := Box.times (l:=(19635415952129/100000000000000 : ℝ)) (u:=(19635415952131/100000000000000 : ℝ)) (Box.absPos b28 (by norm_num)) (73/250 : ℝ) (by norm_num) (by norm_num)
  have b31 := Box.add (l:=(3227739608569/20000000000000 : ℝ)) (u:=(504334313839/3125000000000 : ℝ)) b29 b30 (by norm_num) (by norm_num)
  have b32 := Box.times (l:=(-167159267983699/100000000000000 : ℝ)) (u:=(-10447454248981/6250000000000 : ℝ)) b22 (1 : ℝ) (by norm_num) (by norm_num)
  have b33 := Box.absNeg (l:=(10447454248981/6250000000000 : ℝ)) (u:=(167159267983699/100000000000000 : ℝ)) b32 (by norm_num) (by norm_num) (by norm_num)
  have b34 := Box.times (l:=(-9611657909063/50000000000000 : ℝ)) (u:=(-30757305309/160000000000 : ℝ)) b32 (23/200 : ℝ) (by norm_num) (by norm_num)
  have b35 := Box.times (l:=(23569456785701/50000000000000 : ℝ)) (u:=(11784728392851/25000000000000 : ℝ)) b33 (141/500 : ℝ) (by norm_num) (by norm_num)
  have b36 := Box.add (l:=(6978899438319/25000000000000 : ℝ)) (u:=(27915597753279/100000000000000 : ℝ)) b34 b35 (by norm_num) (by norm_num)
  have b37 := Box.times (l:=(1 : ℝ)) (u:=(1 : ℝ)) (Box.exactVal (1 : ℝ)) (1 : ℝ) (by norm_num) (by norm_num)
  have b38 := Box.times (l:=(-13/250 : ℝ)) (u:=(-13/250 : ℝ)) b37 (-13/250 : ℝ) (by norm_num) (by norm_num)
  have b39 := Box.times (l:=(189/500 : ℝ)) (u:=(189/500 : ℝ)) (Box.absPos b37 (by norm_num)) (189/500 : ℝ) (by norm_num) (by norm_num)
  have b40 := Box.add (l:=(163/500 : ℝ)) (u:=(163/500 : ℝ)) b38 b39 (by norm_num) (by norm_num)
  have b41 := Box.add (l:=(16187323143897/100000000000000 : ℝ)) (u:=(16187323143903/100000000000000 : ℝ)) b27 b31 (by norm_num) (by norm_num)
  have b42 := Box.add (l:=(44102920897173/100000000000000 : ℝ)) (u:=(22051460448591/50000000000000 : ℝ)) b41 b36 (by norm_num) (by norm_num)
  have b43 := Box.add (l:=(76702920897173/100000000000000 : ℝ)) (u:=(38351460448591/50000000000000 : ℝ)) b42 b40 (by norm_num) (by norm_num)
  have b44 := Box.times (l:=(85307194829/100000000000000 : ℝ)) (u:=(85307194831/100000000000000 : ℝ)) b19 (-1 : ℝ) (by norm_num) (by norm_num)
  have b45 := Box.times (l:=(-149287591/6250000000000 : ℝ)) (u:=(-477720291/20000000000000 : ℝ)) b44 (-7/250 : ℝ) (by norm_num) (by norm_num)
  have b46 := Box.times (l:=(46236499597/100000000000000 : ℝ)) (u:=(46236499599/100000000000000 : ℝ)) (Box.absPos b44 (by norm_num)) (271/500 : ℝ) (by norm_num) (by norm_num)
  have b47 := Box.add (l:=(43847898141/100000000000000 : ℝ)) (u:=(1370246817/3125000000000 : ℝ)) b45 b46 (by norm_num) (by norm_num)
  have b48 := Box.times (l:=(-6724457517853/10000000000000 : ℝ)) (u:=(-2689783007141/4000000000000 : ℝ)) b20 (-1 : ℝ) (by norm_num) (by norm_num)
  have b49 := Box.absNeg (l:=(2689783007141/4000000000000 : ℝ)) (u:=(6724457517853/10000000000000 : ℝ)) b48 (by norm_num) (by norm_num) (by norm_num)
  have b50 := Box.times (l:=(3496717909283/100000000000000 : ℝ)) (u:=(874179477321/25000000000000 : ℝ)) b48 (-13/250 : ℝ) (by norm_num) (by norm_num)
  have b51 := Box.times (l:=(19635415952129/100000000000000 : ℝ)) (u:=(19635415952131/100000000000000 : ℝ)) b49 (73/250 : ℝ) (by norm_num) (by norm_num)
  have b52 := Box.add (l:=(5783033465353/25000000000000 : ℝ)) (u:=(4626426772283/20000000000000 : ℝ)) b50 b51 (by norm_num) (by norm_num)
  have b53 := Box.times (l:=(10447454248981/6250000000000 : ℝ)) (u:=(167159267983699/100000000000000 : ℝ)) b22 (-1 : ℝ) (by norm_num) (by norm_num)
  have b54 := Box.times (l:=(30757305309/160000000000 : ℝ)) (u:=(9611657909063/50000000000000 : ℝ)) b53 (23/200 : ℝ) (by norm_num) (by norm_num)
  have b55 := Box.times (l:=(23569456785701/50000000000000 : ℝ)) (u:=(11784728392851/25000000000000 : ℝ)) (Box.absPos b53 (by norm_num)) (141/500 : ℝ) (by norm_num) (by norm_num)
  have b56 := Box.add (l:=(66362229389527/100000000000000 : ℝ)) (u:=(6636222938953/10000000000000 : ℝ)) b54 b55 (by norm_num) (by norm_num)
  have b57 := Box.times (l:=(-1 : ℝ)) (u:=(-1 : ℝ)) (Box.exactVal (1 : ℝ)) (-1 : ℝ) (by norm_num) (by norm_num)
  have b58 := Box.absNeg (l:=(1 : ℝ)) (u:=(1 : ℝ)) b57 (by norm_num) (by norm_num) (by norm_num)
  have b59 := Box.times (l:=(13/250 : ℝ)) (u:=(13/250 : ℝ)) b57 (-13/250 : ℝ) (by norm_num) (by norm_num)
  have b60 := Box.times (l:=(189/500 : ℝ)) (u:=(189/500 : ℝ)) b58 (189/500 : ℝ) (by norm_num) (by norm_num)
  have b61 := Box.add (l:=(43/100 : ℝ)) (u:=(43/100 : ℝ)) b59 b60 (by norm_num) (by norm_num)
  have b62 := Box.add (l:=(23175981759553/100000000000000 : ℝ)) (u:=(23175981759559/100000000000000 : ℝ)) b47 b52 (by norm_num) (by norm_num)
  have b63 := Box.add (l:=(2238455278727/2500000000000 : ℝ)) (u:=(89538211149089/100000000000000 : ℝ)) b62 b56 (by norm_num) (by norm_num)
  have b64 := Box.add (l:=(3313455278727/2500000000000 : ℝ)) (u:=(132538211149089/100000000000000 : ℝ)) b63 b61 (by norm_num) (by norm_num)
  exact Transfer.bound b16 b43 b64 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (Transfer.noisy (Real.exp (-(200 : ℝ) * (1/500 : ℝ))) (Real.exp (-(200 : ℝ) * (1/30 : ℝ))) (Real.exp (-(200 : ℝ) * (1/150 : ℝ))) a b c f (1 : ℝ) (-7/250 : ℝ) (-13/250 : ℝ) (23/200 : ℝ) (-13/250 : ℝ) (271/500 : ℝ) (73/250 : ℝ) (141/500 : ℝ) (189/500 : ℝ) h0 h1 h2 h3)
    (Transfer.noisy (Real.exp (-(200 : ℝ) * (1/500 : ℝ))) (Real.exp (-(200 : ℝ) * (1/30 : ℝ))) (Real.exp (-(200 : ℝ) * (1/150 : ℝ))) a b c f (-1 : ℝ) (-7/250 : ℝ) (-13/250 : ℝ) (23/200 : ℝ) (-13/250 : ℝ) (271/500 : ℝ) (73/250 : ℝ) (141/500 : ℝ) (189/500 : ℝ) h0 h1 h2 h3)

noncomputable def conversion : ℝ :=
  (((((|((((((0 : ℝ) + ((1 : ℝ) * (2275040/591 : ℝ))) + ((Real.exp (-1 : ℝ)) * (-19729460/7683 : ℝ))) + ((Real.exp (-16/15 : ℝ)) * (19729460/7683 : ℝ))) + ((Real.exp (-226/15 : ℝ)) * (-2275040/591 : ℝ))) + ((((((0 : ℝ) + ((1 : ℝ) * (2275040/591 : ℝ))) + ((Real.exp (-1 : ℝ)) * (-19729460/7683 : ℝ))) + ((Real.exp (-16/15 : ℝ)) * (-34835/39 : ℝ))) + ((Real.exp (-226/15 : ℝ)) * (-1165/3 : ℝ))) * (-1 : ℝ)))| * |((((0 : ℝ) + (((1 : ℝ) * ((149150 : ℝ) + ((Real.exp (-5972/3 : ℝ)) * (149450 : ℝ)))) * (113752/4411815 : ℝ))) + (((Real.exp (-5/3 : ℝ)) * ((148900 : ℝ) + ((Real.exp (-5962/3 : ℝ)) * (149200 : ℝ)))) * (-986473/57353595 : ℝ))) + (((Real.exp (-26/15 : ℝ)) * ((148890 : ℝ) + ((Real.exp (-9936/5 : ℝ)) * (149190 : ℝ)))) * (-58159/14847885 : ℝ)))|) / (|(((((0 : ℝ) + ((1 : ℝ) * (2275040/591 : ℝ))) + ((Real.exp (-7/5 : ℝ)) * (-19729460/7683 : ℝ))) + ((Real.exp (-22/15 : ℝ)) * (-34835/39 : ℝ))) + ((Real.exp (-124/5 : ℝ)) * (-1165/3 : ℝ)))| * |((((0 : ℝ) + (((1 : ℝ) * ((151150 : ℝ) + ((Real.exp (-6052/3 : ℝ)) * (151450 : ℝ)))) * (113752/4470915 : ℝ))) + (((Real.exp (-6/5 : ℝ)) * ((150970 : ℝ) + ((Real.exp (-30224/15 : ℝ)) * (151270 : ℝ)))) * (-986473/58121895 : ℝ))) + (((Real.exp (-19/15 : ℝ)) * ((150960 : ℝ) + ((Real.exp (-10074/5 : ℝ)) * (151260 : ℝ)))) * (-58159/15046785 : ℝ)))|)) * Real.pi) * (Real.exp (-19/75 : ℝ))) * (4479/100 : ℝ))

def claim5 : Prop :=
  (4841009/100000 : ℝ) ≤ conversion

private theorem check5 : claim5 := by
  unfold claim5
  have b0 := Box.times (l:=(96236886632825719/25000000000000 : ℝ)) (u:=(384947546531302877/100000000000000 : ℝ)) (Box.exactVal (1 : ℝ)) (2275040/591 : ℝ) (by norm_num) (by norm_num)
  have b1 := Box.add (l:=(96236886632825719/25000000000000 : ℝ)) (u:=(384947546531302877/100000000000000 : ℝ)) (Box.exactVal (0 : ℝ)) b0 (by norm_num) (by norm_num)
  have b2 : Box (Real.exp (-1/2 : ℝ)) (60653065971263/100000000000000 : ℝ) (947704155801/1562500000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-1/2 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b3 := Box.double (l:=(36787944117143/100000000000000 : ℝ)) (u:=(18393972058573/50000000000000 : ℝ)) (y:=(-1 : ℝ)) b2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b4 : Box (Real.exp ((-1 : ℝ))) (36787944117143/100000000000000 : ℝ) (18393972058573/50000000000000 : ℝ) := by
    rw [show (-1 : ℝ) = (-1 : ℝ) by norm_num]
    exact b3
  have b5 := Box.times (l:=(-23617280747802529/25000000000000 : ℝ)) (u:=(-23617280747800603/25000000000000 : ℝ)) b4 (-19729460/7683 : ℝ) (by norm_num) (by norm_num)
  have b6 := Box.add (l:=(7261960588502319/2500000000000 : ℝ)) (u:=(58095684708020093/20000000000000 : ℝ)) b1 b5 (by norm_num) (by norm_num)
  have b7 : Box (Real.exp (-4/15 : ℝ)) (4787052114779/6250000000000 : ℝ) (15318566767293/20000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-4/15 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b8 := Box.double (l:=(58664621951001/100000000000000 : ℝ)) (u:=(14666155487751/25000000000000 : ℝ)) (y:=(-8/15 : ℝ)) b7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b9 := Box.double (l:=(17207689343269/50000000000000 : ℝ)) (u:=(34415378686543/100000000000000 : ℝ)) (y:=(-16/15 : ℝ)) b8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b10 : Box (Real.exp ((-16/15 : ℝ))) (17207689343269/50000000000000 : ℝ) (34415378686543/100000000000000 : ℝ) := by
    rw [show (-16/15 : ℝ) = (-16/15 : ℝ) by norm_num]
    exact b9
  have b11 := Box.times (l:=(22094131107018873/25000000000000 : ℝ)) (u:=(88376524428088333/100000000000000 : ℝ)) b10 (19729460/7683 : ℝ) (by norm_num) (by norm_num)
  have b12 := Box.add (l:=(94713736992042063/25000000000000 : ℝ)) (u:=(189427473984094399/50000000000000 : ℝ)) b6 b11 (by norm_num) (by norm_num)
  have b13 : Box (Real.exp (-113/240 : ℝ)) (62448165001353/100000000000000 : ℝ) (31224082500677/50000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-113/240 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b14 := Box.double (l:=(19498866560181/50000000000000 : ℝ)) (u:=(9749433280091/25000000000000 : ℝ)) (y:=(-113/120 : ℝ)) b13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b15 := Box.double (l:=(15208231885269/100000000000000 : ℝ)) (u:=(1901028985659/12500000000000 : ℝ)) (y:=(-113/60 : ℝ)) b14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b16 := Box.double (l:=(2312903170761/100000000000000 : ℝ)) (u:=(2312903170763/100000000000000 : ℝ)) (y:=(-113/30 : ℝ)) b15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b17 := Box.double (l:=(53495210773/100000000000000 : ℝ)) (u:=(26747605387/50000000000000 : ℝ)) (y:=(-113/15 : ℝ)) b16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b18 := Box.double (l:=(228939/800000000000 : ℝ)) (u:=(894293/3125000000000 : ℝ)) (y:=(-226/15 : ℝ)) b17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b19 : Box (Real.exp ((-226/15 : ℝ))) (228939/800000000000 : ℝ) (894293/3125000000000 : ℝ) := by
    rw [show (-226/15 : ℝ) = (-226/15 : ℝ) by norm_num]
    exact b18
  have b20 := Box.times (l:=(-55080943397/50000000000000 : ℝ)) (u:=(-1721279421/1562500000000 : ℝ)) b19 (-2275040/591 : ℝ) (by norm_num) (by norm_num)
  have b21 := Box.add (l:=(189427418903140729/50000000000000 : ℝ)) (u:=(189427418903152927/50000000000000 : ℝ)) b12 b20 (by norm_num) (by norm_num)
  have b22 := Box.times (l:=(96236886632825719/25000000000000 : ℝ)) (u:=(384947546531302877/100000000000000 : ℝ)) (Box.exactVal (1 : ℝ)) (2275040/591 : ℝ) (by norm_num) (by norm_num)
  have b23 := Box.add (l:=(96236886632825719/25000000000000 : ℝ)) (u:=(384947546531302877/100000000000000 : ℝ)) (Box.exactVal (0 : ℝ)) b22 (by norm_num) (by norm_num)
  have b24 := Box.times (l:=(-23617280747802529/25000000000000 : ℝ)) (u:=(-23617280747800603/25000000000000 : ℝ)) b4 (-19729460/7683 : ℝ) (by norm_num) (by norm_num)
  have b25 := Box.add (l:=(7261960588502319/2500000000000 : ℝ)) (u:=(58095684708020093/20000000000000 : ℝ)) b23 b24 (by norm_num) (by norm_num)
  have b26 := Box.times (l:=(-15369996365970839/50000000000000 : ℝ)) (u:=(-30739992731937211/100000000000000 : ℝ)) b10 (-34835/39 : ℝ) (by norm_num) (by norm_num)
  have b27 := Box.add (l:=(129869215404075541/50000000000000 : ℝ)) (u:=(129869215404081627/50000000000000 : ℝ)) b25 b26 (by norm_num) (by norm_num)
  have b28 := Box.times (l:=(-5556540507/50000000000000 : ℝ)) (u:=(-17780929/160000000000 : ℝ)) b19 (-1165/3 : ℝ) (by norm_num) (by norm_num)
  have b29 := Box.add (l:=(64934604923767517/25000000000000 : ℝ)) (u:=(259738419695082629/100000000000000 : ℝ)) b27 b28 (by norm_num) (by norm_num)
  have b30 := Box.times (l:=(-259738419695082629/100000000000000 : ℝ)) (u:=(-64934604923767517/25000000000000 : ℝ)) b29 (-1 : ℝ) (by norm_num) (by norm_num)
  have b31 := Box.add (l:=(119116418111198829/100000000000000 : ℝ)) (u:=(59558209055617893/50000000000000 : ℝ)) b21 b30 (by norm_num) (by norm_num)
  have b32 : Box (Real.exp (-1/2 : ℝ)) (60653065971263/100000000000000 : ℝ) (947704155801/1562500000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-1/2 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b33 := Box.double (l:=(36787944117143/100000000000000 : ℝ)) (u:=(18393972058573/50000000000000 : ℝ)) (y:=(-1 : ℝ)) b32 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b34 := Box.double (l:=(676676416183/5000000000000 : ℝ)) (u:=(13533528323663/100000000000000 : ℝ)) (y:=(-2 : ℝ)) b33 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b35 := Box.double (l:=(1831563888873/100000000000000 : ℝ)) (u:=(915781944437/50000000000000 : ℝ)) (y:=(-4 : ℝ)) b34 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b36 := Box.double (l:=(3354626279/10000000000000 : ℝ)) (u:=(33546262791/100000000000000 : ℝ)) (y:=(-8 : ℝ)) b35 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b37 := Box.double (l:=(11253517/100000000000000 : ℝ)) (u:=(5626759/50000000000000 : ℝ)) (y:=(-16 : ℝ)) b36 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b38 := Box.double (l:=(1/100000000000000 : ℝ)) (u:=(1/50000000000000 : ℝ)) (y:=(-32 : ℝ)) b37 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b39 : Box (Real.exp ((-32 : ℝ))) (1/100000000000000 : ℝ) (1/50000000000000 : ℝ) := by
    rw [show (-32 : ℝ) = (-32 : ℝ) by norm_num]
    exact b38
  have b40 : Box (Real.exp (-5972/3 : ℝ)) 0 (1/50000000000000 : ℝ) :=
    ⟨(Real.exp_pos _).le, le_trans (Real.exp_le_exp.mpr (by norm_num)) b39.2⟩
  have b41 := Box.times (l:=(0 : ℝ)) (u:=(2989/1000000000000 : ℝ)) b40 (149450 : ℝ) (by norm_num) (by norm_num)
  have b42 := Box.add (l:=(149150 : ℝ)) (u:=(149150000000002989/1000000000000 : ℝ)) (Box.exactVal (149150 : ℝ)) b41 (by norm_num) (by norm_num)
  have b43 := Box.mul (l:=(149150 : ℝ)) (u:=(149150000000002989/1000000000000 : ℝ)) (Box.exactVal (1 : ℝ)) b42 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b44 := Box.times (l:=(192280397070140067/50000000000000 : ℝ)) (u:=(384560794140287841/100000000000000 : ℝ)) b43 (113752/4411815 : ℝ) (by norm_num) (by norm_num)
  have b45 := Box.add (l:=(192280397070140067/50000000000000 : ℝ)) (u:=(384560794140287841/100000000000000 : ℝ)) (Box.exactVal (0 : ℝ)) b44 (by norm_num) (by norm_num)
  have b46 : Box (Real.exp (-5/12 : ℝ)) (16481015755011/25000000000000 : ℝ) (13184812604009/20000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-5/12 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b47 := Box.double (l:=(43459820850707/100000000000000 : ℝ)) (u:=(43459820850709/100000000000000 : ℝ)) (y:=(-5/6 : ℝ)) b46 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b48 := Box.double (l:=(3777512056751/20000000000000 : ℝ)) (u:=(9443780141879/50000000000000 : ℝ)) (y:=(-5/3 : ℝ)) b47 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b49 : Box (Real.exp ((-5/3 : ℝ))) (3777512056751/20000000000000 : ℝ) (9443780141879/50000000000000 : ℝ) := by
    rw [show (-5/3 : ℝ) = (-5/3 : ℝ) by norm_num]
    exact b48
  have b50 : Box (Real.exp (-5962/3 : ℝ)) 0 (1/50000000000000 : ℝ) :=
    ⟨(Real.exp_pos _).le, le_trans (Real.exp_le_exp.mpr (by norm_num)) b39.2⟩
  have b51 := Box.times (l:=(0 : ℝ)) (u:=(373/125000000000 : ℝ)) b50 (149200 : ℝ) (by norm_num) (by norm_num)
  have b52 := Box.add (l:=(148900 : ℝ)) (u:=(18612500000000373/125000000000 : ℝ)) (Box.exactVal (148900 : ℝ)) b51 (by norm_num) (by norm_num)
  have b53 := Box.mul (l:=(5624715452502239/200000000000 : ℝ)) (u:=(2812357726251622561/100000000000000 : ℝ)) b49 b52 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b54 := Box.times (l:=(-1209302992815279/2500000000000 : ℝ)) (u:=(-48372119712602507/100000000000000 : ℝ)) b53 (-986473/57353595 : ℝ) (by norm_num) (by norm_num)
  have b55 := Box.add (l:=(168094337213834487/50000000000000 : ℝ)) (u:=(168094337213842667/50000000000000 : ℝ)) b45 b54 (by norm_num) (by norm_num)
  have b56 : Box (Real.exp (-13/30 : ℝ)) (1296688682003/2000000000000 : ℝ) (64834434100151/100000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-13/30 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b57 := Box.double (l:=(21017519225433/50000000000000 : ℝ)) (u:=(42035038450869/100000000000000 : ℝ)) (y:=(-13/15 : ℝ)) b56 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b58 := Box.double (l:=(17669444575657/100000000000000 : ℝ)) (u:=(17669444575661/100000000000000 : ℝ)) (y:=(-26/15 : ℝ)) b57 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b59 : Box (Real.exp ((-26/15 : ℝ))) (17669444575657/100000000000000 : ℝ) (17669444575661/100000000000000 : ℝ) := by
    rw [show (-26/15 : ℝ) = (-26/15 : ℝ) by norm_num]
    exact b58
  have b60 : Box (Real.exp (-9936/5 : ℝ)) 0 (1/50000000000000 : ℝ) :=
    ⟨(Real.exp_pos _).le, le_trans (Real.exp_le_exp.mpr (by norm_num)) b39.2⟩
  have b61 := Box.times (l:=(0 : ℝ)) (u:=(14919/5000000000000 : ℝ)) b60 (149190 : ℝ) (by norm_num) (by norm_num)
  have b62 := Box.add (l:=(148890 : ℝ)) (u:=(744450000000014919/5000000000000 : ℝ)) (Box.exactVal (148890 : ℝ)) b61 (by norm_num) (by norm_num)
  have b63 := Box.mul (l:=(263080360286957073/10000000000000 : ℝ)) (u:=(2630803602870219013/100000000000000 : ℝ)) b59 b62 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b64 := Box.times (l:=(-10304828380562557/100000000000000 : ℝ)) (u:=(-644051773785001/6250000000000 : ℝ)) b63 (-58159/14847885 : ℝ) (by norm_num) (by norm_num)
  have b65 := Box.add (l:=(325883846047106417/100000000000000 : ℝ)) (u:=(162941923023562659/50000000000000 : ℝ)) b55 b64 (by norm_num) (by norm_num)
  have b66 := Box.mul (l:=(388181164614326777283/100000000000000 : ℝ)) (u:=(388181164614469728371/100000000000000 : ℝ)) (Box.absPos b31 (by norm_num)) (Box.absPos b65 (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b67 := Box.times (l:=(96236886632825719/25000000000000 : ℝ)) (u:=(384947546531302877/100000000000000 : ℝ)) (Box.exactVal (1 : ℝ)) (2275040/591 : ℝ) (by norm_num) (by norm_num)
  have b68 := Box.add (l:=(96236886632825719/25000000000000 : ℝ)) (u:=(384947546531302877/100000000000000 : ℝ)) (Box.exactVal (0 : ℝ)) b67 (by norm_num) (by norm_num)
  have b69 : Box (Real.exp (-7/20 : ℝ)) (70468808971871/100000000000000 : ℝ) (2202150280371/3125000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-7/20 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b70 := Box.double (l:=(2482926518957/5000000000000 : ℝ)) (u:=(24829265189571/50000000000000 : ℝ)) (y:=(-7/10 : ℝ)) b69 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b71 := Box.double (l:=(24659696394159/100000000000000 : ℝ)) (u:=(12329848197081/50000000000000 : ℝ)) (y:=(-7/5 : ℝ)) b70 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b72 : Box (Real.exp ((-7/5 : ℝ))) (24659696394159/100000000000000 : ℝ) (12329848197081/50000000000000 : ℝ) := by
    rw [show (-7/5 : ℝ) = (-7/5 : ℝ) by norm_num]
    exact b71
  have b73 := Box.times (l:=(-31662273436207433/50000000000000 : ℝ)) (u:=(-63324546872407161/100000000000000 : ℝ)) b72 (-19729460/7683 : ℝ) (by norm_num) (by norm_num)
  have b74 := Box.add (l:=(32162299965888801/10000000000000 : ℝ)) (u:=(80405749914723929/25000000000000 : ℝ)) b68 b73 (by norm_num) (by norm_num)
  have b75 : Box (Real.exp (-11/30 : ℝ)) (17326015502161/25000000000000 : ℝ) (13860812401729/20000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-11/30 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b76 := Box.double (l:=(48030530108979/100000000000000 : ℝ)) (u:=(24015265054491/50000000000000 : ℝ)) (y:=(-11/15 : ℝ)) b75 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b77 := Box.double (l:=(4613863645099/20000000000000 : ℝ)) (u:=(23069318225499/100000000000000 : ℝ)) (y:=(-22/15 : ℝ)) b76 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b78 : Box (Real.exp ((-22/15 : ℝ))) (4613863645099/20000000000000 : ℝ) (23069318225499/100000000000000 : ℝ) := by
    rw [show (-22/15 : ℝ) = (-22/15 : ℝ) by norm_num]
    exact b77
  have b79 := Box.times (l:=(-4121126668642347/20000000000000 : ℝ)) (u:=(-10302816671604081/50000000000000 : ℝ)) b78 (-34835/39 : ℝ) (by norm_num) (by norm_num)
  have b80 := Box.add (l:=(12040694652627051/4000000000000 : ℝ)) (u:=(150508683157843777/50000000000000 : ℝ)) b74 b79 (by norm_num) (by norm_num)
  have b81 : Box (Real.exp (-31/80 : ℝ)) (67875163425141/100000000000000 : ℝ) (33937581712571/50000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-31/80 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b82 := Box.double (l:=(9214075619979/20000000000000 : ℝ)) (u:=(23035189049949/50000000000000 : ℝ)) (y:=(-31/40 : ℝ)) b81 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b83 := Box.double (l:=(1326549836417/6250000000000 : ℝ)) (u:=(5306199345669/25000000000000 : ℝ)) (y:=(-31/20 : ℝ)) b82 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b84 := Box.double (l:=(2252460119677/50000000000000 : ℝ)) (u:=(4504920239357/100000000000000 : ℝ)) (y:=(-31/10 : ℝ)) b83 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b85 := Box.double (l:=(202943063629/100000000000000 : ℝ)) (u:=(20294306363/10000000000000 : ℝ)) (y:=(-31/5 : ℝ)) b84 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b86 := Box.double (l:=(41185887/10000000000000 : ℝ)) (u:=(411858871/100000000000000 : ℝ)) (y:=(-62/5 : ℝ)) b85 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b87 := Box.double (l:=(53/3125000000000 : ℝ)) (u:=(1697/100000000000000 : ℝ)) (y:=(-124/5 : ℝ)) b86 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b88 : Box (Real.exp ((-124/5 : ℝ))) (53/3125000000000 : ℝ) (1697/100000000000000 : ℝ) := by
    rw [show (-124/5 : ℝ) = (-124/5 : ℝ) by norm_num]
    exact b87
  have b89 := Box.times (l:=(-329501/50000000000000 : ℝ)) (u:=(-658613/100000000000000 : ℝ)) b88 (-1165/3 : ℝ) (by norm_num) (by norm_num)
  have b90 := Box.add (l:=(301017366315017273/100000000000000 : ℝ)) (u:=(301017366315028941/100000000000000 : ℝ)) b80 b89 (by norm_num) (by norm_num)
  have b91 : Box (Real.exp (-6052/3 : ℝ)) 0 (1/50000000000000 : ℝ) :=
    ⟨(Real.exp_pos _).le, le_trans (Real.exp_le_exp.mpr (by norm_num)) b39.2⟩
  have b92 := Box.times (l:=(0 : ℝ)) (u:=(3029/1000000000000 : ℝ)) b91 (151450 : ℝ) (by norm_num) (by norm_num)
  have b93 := Box.add (l:=(151150 : ℝ)) (u:=(151150000000003029/1000000000000 : ℝ)) (Box.exactVal (151150 : ℝ)) b92 (by norm_num) (by norm_num)
  have b94 := Box.mul (l:=(151150 : ℝ)) (u:=(151150000000003029/1000000000000 : ℝ)) (Box.exactVal (1 : ℝ)) b93 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b95 := Box.times (l:=(384565906531437077/100000000000000 : ℝ)) (u:=(24035369158215299/6250000000000 : ℝ)) b94 (113752/4470915 : ℝ) (by norm_num) (by norm_num)
  have b96 := Box.add (l:=(384565906531437077/100000000000000 : ℝ)) (u:=(24035369158215299/6250000000000 : ℝ)) (Box.exactVal (0 : ℝ)) b95 (by norm_num) (by norm_num)
  have b97 : Box (Real.exp (-3/10 : ℝ)) (74081822068171/100000000000000 : ℝ) (18520455517043/25000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-3/10 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b98 := Box.double (l:=(54881163609401/100000000000000 : ℝ)) (u:=(54881163609403/100000000000000 : ℝ)) (y:=(-3/5 : ℝ)) b97 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b99 := Box.double (l:=(15059710595609/50000000000000 : ℝ)) (u:=(30119421191221/100000000000000 : ℝ)) (y:=(-6/5 : ℝ)) b98 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b100 : Box (Real.exp ((-6/5 : ℝ))) (15059710595609/50000000000000 : ℝ) (30119421191221/100000000000000 : ℝ) := by
    rw [show (-6/5 : ℝ) = (-6/5 : ℝ) by norm_num]
    exact b99
  have b101 : Box (Real.exp (-30224/15 : ℝ)) 0 (1/50000000000000 : ℝ) :=
    ⟨(Real.exp_pos _).le, le_trans (Real.exp_le_exp.mpr (by norm_num)) b39.2⟩
  have b102 := Box.times (l:=(0 : ℝ)) (u:=(15127/5000000000000 : ℝ)) b101 (151270 : ℝ) (by norm_num) (by norm_num)
  have b103 := Box.add (l:=(150970 : ℝ)) (u:=(754850000000015127/5000000000000 : ℝ)) (Box.exactVal (150970 : ℝ)) b102 (by norm_num) (by norm_num)
  have b104 := Box.mul (l:=(227356450861909073/5000000000000 : ℝ)) (u:=(2273564508619362747/50000000000000 : ℝ)) b100 b103 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b105 := Box.times (l:=(-77176079737636519/100000000000000 : ℝ)) (u:=(-19294019934406821/25000000000000 : ℝ)) b104 (-986473/58121895 : ℝ) (by norm_num) (by norm_num)
  have b106 := Box.add (l:=(153694913396900279/50000000000000 : ℝ)) (u:=(122955930717527/40000000000 : ℝ)) b96 b105 (by norm_num) (by norm_num)
  have b107 : Box (Real.exp (-19/60 : ℝ)) (72857357251139/100000000000000 : ℝ) (3642867862557/5000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-19/60 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b108 := Box.double (l:=(265409725281/500000000000 : ℝ)) (u:=(53081945056203/100000000000000 : ℝ)) (y:=(-19/30 : ℝ)) b107 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b109 := Box.double (l:=(14088464454747/50000000000000 : ℝ)) (u:=(14088464454749/50000000000000 : ℝ)) (y:=(-19/15 : ℝ)) b108 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b110 : Box (Real.exp ((-19/15 : ℝ))) (14088464454747/50000000000000 : ℝ) (14088464454749/50000000000000 : ℝ) := by
    rw [show (-19/15 : ℝ) = (-19/15 : ℝ) by norm_num]
    exact b109
  have b111 : Box (Real.exp (-10074/5 : ℝ)) 0 (1/50000000000000 : ℝ) :=
    ⟨(Real.exp_pos _).le, le_trans (Real.exp_le_exp.mpr (by norm_num)) b39.2⟩
  have b112 := Box.times (l:=(0 : ℝ)) (u:=(7563/2500000000000 : ℝ)) b111 (151260 : ℝ) (by norm_num) (by norm_num)
  have b113 := Box.add (l:=(150960 : ℝ)) (u:=(377400000000007563/2500000000000 : ℝ)) (Box.exactVal (150960 : ℝ)) b112 (by norm_num) (by norm_num)
  have b114 := Box.mul (l:=(26584932426107589/625000000000 : ℝ)) (u:=(4253589188177903321/100000000000000 : ℝ)) b110 b113 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b115 := Box.times (l:=(-16441020031537547/100000000000000 : ℝ)) (u:=(-8220510015767441/50000000000000 : ℝ)) b114 (-58159/15046785 : ℝ) (by norm_num) (by norm_num)
  have b116 := Box.add (l:=(290948806762263011/100000000000000 : ℝ)) (u:=(145474403381141309/50000000000000 : ℝ)) b106 b115 (by norm_num) (by norm_num)
  have b117 := Box.mul (l:=(875806435440732994593/100000000000000 : ℝ)) (u:=(35032257417633038519/4000000000000 : ℝ)) (Box.absPos b90 (by norm_num)) (Box.absPos b116 (by norm_num)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b118 := Box.div (l:=(11080678015883/25000000000000 : ℝ)) (u:=(22161356031777/50000000000000 : ℝ)) b66 b117 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have piBox : Box Real.pi 3.141592 3.141593 :=
    ⟨Real.pi_gt_d6.le, Real.pi_lt_d6.le⟩
  have b120 := Box.mul (l:=(27848775527419/20000000000000 : ℝ)) (u:=(139243921959877/100000000000000 : ℝ)) b118 piBox (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b121 : Box (Real.exp (-19/75 : ℝ)) (77620910232877/100000000000000 : ℝ) (38810455116439/50000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-19/75 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b122 : Box (Real.exp ((-19/75 : ℝ))) (77620910232877/100000000000000 : ℝ) (38810455116439/50000000000000 : ℝ) := by
    rw [show (-19/75 : ℝ) = (-19/75 : ℝ) by norm_num]
    exact b121
  have b123 := Box.mul (l:=(54041182632733/50000000000000 : ℝ)) (u:=(21616479933843/20000000000000 : ℝ)) b120 b122 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b124 := Box.times (l:=(2420504570120111/50000000000000 : ℝ)) (u:=(242050534059207/5000000000000 : ℝ)) b123 (4479/100 : ℝ) (by norm_num) (by norm_num)
  exact le_trans (by norm_num) b124.1

def claim6 : Prop :=
  ∀ (s : Finset ℕ) (m w : ℕ → ℝ) (v o : ℝ), 0 ≤ v →
  (∀ i ∈ s, (1/500 : ℝ) ≤ m i ∧ m i ≤ (1/30 : ℝ)) → (∀ i ∈ s, 0 ≤ w i) →
  Layered.readAt s m w v o (1/150 : ℝ) (8 : ℝ) ≤ (506/25 : ℝ) → (-23/25 : ℝ) ≤ Layered.readAt s m w v o (1/150 : ℝ) (188 : ℝ) →
  (-89/250 : ℝ) ≤ Layered.readAt s m w v o (1/150 : ℝ) (584 : ℝ) →
  (40 : ℝ) ≤ (∑ i ∈ s, w i * Layered.dropAt (584 : ℝ) (m i)) →
  (1187441/100000 : ℝ) < v

private theorem check6 : claim6 := by
  unfold claim6
  intro s m w v o hv hm hw hx hy hz level
  have b0 : Box (Real.exp (-73/150 : ℝ)) (61467188942979/100000000000000 : ℝ) (3073359447149/5000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-73/150 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b1 := Box.double (l:=(18891076582759/50000000000000 : ℝ)) (u:=(37782153165521/100000000000000 : ℝ)) (y:=(-73/75 : ℝ)) b0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b2 := Box.double (l:=(7137455489113/50000000000000 : ℝ)) (u:=(14274910978229/100000000000000 : ℝ)) (y:=(-146/75 : ℝ)) b1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b3 := Box.double (l:=(1018865417181/50000000000000 : ℝ)) (u:=(509432708591/25000000000000 : ℝ)) (y:=(-292/75 : ℝ)) b2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b4 : Box (Real.exp (-(584 : ℝ) * (1/150 : ℝ))) (1018865417181/50000000000000 : ℝ) (509432708591/25000000000000 : ℝ) := by
    rw [show -(584 : ℝ) * (1/150 : ℝ) = (-292/75 : ℝ) by norm_num]
    exact b3
  have b5 := Box.sub (l:=(24490567291409/25000000000000 : ℝ)) (u:=(48981134582819/50000000000000 : ℝ)) (Box.exactVal (1 : ℝ)) b4 (by norm_num) (by norm_num)
  have b6 : Box (Real.exp (-4/75 : ℝ)) (94806393849339/100000000000000 : ℝ) (4740319692467/5000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-4/75 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b7 : Box (Real.exp (-(8 : ℝ) * (1/150 : ℝ))) (94806393849339/100000000000000 : ℝ) (4740319692467/5000000000000 : ℝ) := by
    rw [show -(8 : ℝ) * (1/150 : ℝ) = (-4/75 : ℝ) by norm_num]
    exact b6
  have b8 : Box (Real.exp (-47/150 : ℝ)) (1462012406437/2000000000000 : ℝ) (73100620321851/100000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-47/150 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b9 := Box.double (l:=(6679625864299/12500000000000 : ℝ)) (u:=(10687401382879/20000000000000 : ℝ)) (y:=(-47/75 : ℝ)) b8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b10 := Box.double (l:=(28555137079687/100000000000000 : ℝ)) (u:=(28555137079691/100000000000000 : ℝ)) (y:=(-94/75 : ℝ)) b9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b11 : Box (Real.exp (-(188 : ℝ) * (1/150 : ℝ))) (28555137079687/100000000000000 : ℝ) (28555137079691/100000000000000 : ℝ) := by
    rw [show -(188 : ℝ) * (1/150 : ℝ) = (-94/75 : ℝ) by norm_num]
    exact b10
  have b12 := Box.sub (l:=(4140703548103/6250000000000 : ℝ)) (u:=(66251256769653/100000000000000 : ℝ)) b7 b11 (by norm_num) (by norm_num)
  have b13 := Box.mul (l:=(33633984368083/100000000000000 : ℝ)) (u:=(33633984368087/100000000000000 : ℝ)) (Box.exactVal (5076731523/10000000000 : ℝ)) b12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b14 : Box (Real.exp (-73/150 : ℝ)) (61467188942979/100000000000000 : ℝ) (3073359447149/5000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-73/150 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b15 := Box.double (l:=(18891076582759/50000000000000 : ℝ)) (u:=(37782153165521/100000000000000 : ℝ)) (y:=(-73/75 : ℝ)) b14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b16 := Box.double (l:=(7137455489113/50000000000000 : ℝ)) (u:=(14274910978229/100000000000000 : ℝ)) (y:=(-146/75 : ℝ)) b15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b17 := Box.double (l:=(1018865417181/50000000000000 : ℝ)) (u:=(509432708591/25000000000000 : ℝ)) (y:=(-292/75 : ℝ)) b16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b18 : Box (Real.exp (-(584 : ℝ) * (1/150 : ℝ))) (1018865417181/50000000000000 : ℝ) (509432708591/25000000000000 : ℝ) := by
    rw [show -(584 : ℝ) * (1/150 : ℝ) = (-292/75 : ℝ) by norm_num]
    exact b17
  have b19 := Box.sub (l:=(3710746520599/4000000000000 : ℝ)) (u:=(46384331507489/50000000000000 : ℝ)) b7 b18 (by norm_num) (by norm_num)
  have b20 := Box.mul (l:=(74139826321763/100000000000000 : ℝ)) (u:=(74139826321767/100000000000000 : ℝ)) (Box.exactVal (7991904153/10000000000 : ℝ)) b19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b21 := Box.add (l:=(53886905344923/50000000000000 : ℝ)) (u:=(53886905344927/50000000000000 : ℝ)) b13 b20 (by norm_num) (by norm_num)
  have b22 : Box (Real.exp (-2/125 : ℝ)) (12301591500691/12500000000000 : ℝ) (98412732005529/100000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-2/125 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b23 : Box (Real.exp (-(8 : ℝ) * (1/500 : ℝ))) (12301591500691/12500000000000 : ℝ) (98412732005529/100000000000000 : ℝ) := by
    rw [show -(8 : ℝ) * (1/500 : ℝ) = (-2/125 : ℝ) by norm_num]
    exact b22
  have b24 : Box (Real.exp (-47/125 : ℝ)) (6866023330423/10000000000000 : ℝ) (68660233304231/100000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-47/125 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b25 : Box (Real.exp (-(188 : ℝ) * (1/500 : ℝ))) (6866023330423/10000000000000 : ℝ) (68660233304231/100000000000000 : ℝ) := by
    rw [show -(188 : ℝ) * (1/500 : ℝ) = (-47/125 : ℝ) by norm_num]
    exact b24
  have b26 := Box.sub (l:=(29752498701297/100000000000000 : ℝ)) (u:=(29752498701299/100000000000000 : ℝ)) b23 b25 (by norm_num) (by norm_num)
  have b27 := Box.mul (l:=(15104544804489/100000000000000 : ℝ)) (u:=(15104544804491/100000000000000 : ℝ)) (Box.exactVal (5076731523/10000000000 : ℝ)) b26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b28 : Box (Real.exp (-73/250 : ℝ)) (14935370719467/20000000000000 : ℝ) (9334606699667/12500000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-73/250 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b29 := Box.double (l:=(27883162315989/50000000000000 : ℝ)) (u:=(2788316231599/5000000000000 : ℝ)) (y:=(-73/125 : ℝ)) b28 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b30 := Box.double (l:=(31098829629591/100000000000000 : ℝ)) (u:=(15549414814797/50000000000000 : ℝ)) (y:=(-146/125 : ℝ)) b29 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b31 : Box (Real.exp (-(584 : ℝ) * (1/500 : ℝ))) (31098829629591/100000000000000 : ℝ) (15549414814797/50000000000000 : ℝ) := by
    rw [show -(584 : ℝ) * (1/500 : ℝ) = (-146/125 : ℝ) by norm_num]
    exact b30
  have b32 := Box.sub (l:=(33656951187967/50000000000000 : ℝ)) (u:=(33656951187969/50000000000000 : ℝ)) b23 b31 (by norm_num) (by norm_num)
  have b33 := Box.mul (l:=(26898312797643/50000000000000 : ℝ)) (u:=(5379662559529/10000000000000 : ℝ)) (Box.exactVal (7991904153/10000000000 : ℝ)) b32 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b34 := Box.add (l:=(2756046815991/4000000000000 : ℝ)) (u:=(68901170399781/100000000000000 : ℝ)) b27 b33 (by norm_num) (by norm_num)
  have b35 : Box (Real.exp (-73/250 : ℝ)) (14935370719467/20000000000000 : ℝ) (9334606699667/12500000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-73/250 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b36 := Box.double (l:=(27883162315989/50000000000000 : ℝ)) (u:=(2788316231599/5000000000000 : ℝ)) (y:=(-73/125 : ℝ)) b35 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b37 := Box.double (l:=(31098829629591/100000000000000 : ℝ)) (u:=(15549414814797/50000000000000 : ℝ)) (y:=(-146/125 : ℝ)) b36 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b38 : Box (Real.exp (-(584 : ℝ) * (1/500 : ℝ))) (31098829629591/100000000000000 : ℝ) (15549414814797/50000000000000 : ℝ) := by
    rw [show -(584 : ℝ) * (1/500 : ℝ) = (-146/125 : ℝ) by norm_num]
    exact b37
  have b39 := Box.sub (l:=(34450585185203/50000000000000 : ℝ)) (u:=(68901170370409/100000000000000 : ℝ)) (Box.exactVal (1 : ℝ)) b38 (by norm_num) (by norm_num)
  have lo : Layered.dropAt (584 : ℝ) (1/500 : ℝ) < Mixtures.response (8 : ℝ) (188 : ℝ) (584 : ℝ) (5076731523/10000000000 : ℝ) (7991904153/10000000000 : ℝ) (1/500 : ℝ)  :=
    lt_of_le_of_lt b39.2 (lt_of_lt_of_le (by norm_num) b34.1)
  have b41 : Box (Real.exp (-4/15 : ℝ)) (4787052114779/6250000000000 : ℝ) (15318566767293/20000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-4/15 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b42 : Box (Real.exp (-(8 : ℝ) * (1/30 : ℝ))) (4787052114779/6250000000000 : ℝ) (15318566767293/20000000000000 : ℝ) := by
    rw [show -(8 : ℝ) * (1/30 : ℝ) = (-4/15 : ℝ) by norm_num]
    exact b41
  have b43 : Box (Real.exp (-47/120 : ℝ)) (8449117327607/12500000000000 : ℝ) (67592938620857/100000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-47/120 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b44 := Box.double (l:=(11422013378507/25000000000000 : ℝ)) (u:=(4568805351403/10000000000000 : ℝ)) (y:=(-47/60 : ℝ)) b43 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b45 := Box.double (l:=(10436991169503/50000000000000 : ℝ)) (u:=(20873982339009/100000000000000 : ℝ)) (y:=(-47/30 : ℝ)) b44 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b46 := Box.double (l:=(4357231386891/100000000000000 : ℝ)) (u:=(4357231386893/100000000000000 : ℝ)) (y:=(-47/15 : ℝ)) b45 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b47 := Box.double (l:=(189854653589/100000000000000 : ℝ)) (u:=(18985465359/10000000000000 : ℝ)) (y:=(-94/15 : ℝ)) b46 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b48 : Box (Real.exp (-(188 : ℝ) * (1/30 : ℝ))) (189854653589/100000000000000 : ℝ) (18985465359/10000000000000 : ℝ) := by
    rw [show -(188 : ℝ) * (1/30 : ℝ) = (-94/15 : ℝ) by norm_num]
    exact b47
  have b49 := Box.sub (l:=(38201489591437/50000000000000 : ℝ)) (u:=(19100744795719/25000000000000 : ℝ)) b42 b48 (by norm_num) (by norm_num)
  have b50 := Box.mul (l:=(242423383043/625000000000 : ℝ)) (u:=(19393870643441/50000000000000 : ℝ)) (Box.exactVal (5076731523/10000000000 : ℝ)) b49 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b51 : Box (Real.exp (-73/240 : ℝ)) (73773789988701/100000000000000 : ℝ) (36886894994351/50000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-73/240 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b52 := Box.double (l:=(54425720892969/100000000000000 : ℝ)) (u:=(13606430223243/25000000000000 : ℝ)) (y:=(-73/120 : ℝ)) b51 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b53 := Box.double (l:=(29621590947193/100000000000000 : ℝ)) (u:=(29621590947197/100000000000000 : ℝ)) (y:=(-73/60 : ℝ)) b52 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b54 := Box.double (l:=(2193596625607/25000000000000 : ℝ)) (u:=(8774386502431/100000000000000 : ℝ)) (y:=(-73/30 : ℝ)) b53 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b55 := Box.double (l:=(769898584939/100000000000000 : ℝ)) (u:=(769898584941/100000000000000 : ℝ)) (y:=(-73/15 : ℝ)) b54 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b56 := Box.double (l:=(592743831/10000000000000 : ℝ)) (u:=(5927438311/100000000000000 : ℝ)) (y:=(-146/15 : ℝ)) b55 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b57 := Box.double (l:=(70269/20000000000000 : ℝ)) (u:=(175673/50000000000000 : ℝ)) (y:=(-292/15 : ℝ)) b56 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b58 : Box (Real.exp (-(584 : ℝ) * (1/30 : ℝ))) (70269/20000000000000 : ℝ) (175673/50000000000000 : ℝ) := by
    rw [show -(584 : ℝ) * (1/30 : ℝ) = (-292/15 : ℝ) by norm_num]
    exact b57
  have b59 := Box.sub (l:=(38296416742559/50000000000000 : ℝ)) (u:=(239352604641/312500000000 : ℝ)) b42 b58 (by norm_num) (by norm_num)
  have b60 := Box.mul (l:=(2448490336079/4000000000000 : ℝ)) (u:=(61212258401977/100000000000000 : ℝ)) (Box.exactVal (7991904153/10000000000 : ℝ)) b59 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b61 := Box.add (l:=(19999999937771/20000000000000 : ℝ)) (u:=(99999999688859/100000000000000 : ℝ)) b50 b60 (by norm_num) (by norm_num)
  have b62 : Box (Real.exp (-73/240 : ℝ)) (73773789988701/100000000000000 : ℝ) (36886894994351/50000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-73/240 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b63 := Box.double (l:=(54425720892969/100000000000000 : ℝ)) (u:=(13606430223243/25000000000000 : ℝ)) (y:=(-73/120 : ℝ)) b62 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b64 := Box.double (l:=(29621590947193/100000000000000 : ℝ)) (u:=(29621590947197/100000000000000 : ℝ)) (y:=(-73/60 : ℝ)) b63 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b65 := Box.double (l:=(2193596625607/25000000000000 : ℝ)) (u:=(8774386502431/100000000000000 : ℝ)) (y:=(-73/30 : ℝ)) b64 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b66 := Box.double (l:=(769898584939/100000000000000 : ℝ)) (u:=(769898584941/100000000000000 : ℝ)) (y:=(-73/15 : ℝ)) b65 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b67 := Box.double (l:=(592743831/10000000000000 : ℝ)) (u:=(5927438311/100000000000000 : ℝ)) (y:=(-146/15 : ℝ)) b66 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b68 := Box.double (l:=(70269/20000000000000 : ℝ)) (u:=(175673/50000000000000 : ℝ)) (y:=(-292/15 : ℝ)) b67 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b69 : Box (Real.exp (-(584 : ℝ) * (1/30 : ℝ))) (70269/20000000000000 : ℝ) (175673/50000000000000 : ℝ) := by
    rw [show -(584 : ℝ) * (1/30 : ℝ) = (-292/15 : ℝ) by norm_num]
    exact b68
  have b70 := Box.sub (l:=(49999999824327/50000000000000 : ℝ)) (u:=(19999999929731/20000000000000 : ℝ)) (Box.exactVal (1 : ℝ)) b69 (by norm_num) (by norm_num)
  have hi : Layered.dropAt (584 : ℝ) (1/30 : ℝ) < Mixtures.response (8 : ℝ) (188 : ℝ) (584 : ℝ) (5076731523/10000000000 : ℝ) (7991904153/10000000000 : ℝ) (1/30 : ℝ)  :=
    lt_of_le_of_lt b70.2 (lt_of_lt_of_le (by norm_num) b61.1)
  exact Mixtures.threshold (r:=(1187441/100000 : ℝ)) (t:=(40 : ℝ)) (b:=(8 : ℝ)) (c:=(188 : ℝ)) (d:=(584 : ℝ))
    (B:=(5076731523/10000000000 : ℝ)) (C:=(7991904153/10000000000 : ℝ)) (l:=(1/500 : ℝ)) (u:=(1/30 : ℝ)) s m w v o (1/150 : ℝ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) lo hi hm hw hx hy hz b21 hv (by norm_num) (by norm_num) level

def claim7 : Prop :=
  ∀ (s : Finset ℕ) (m w : ℕ → ℝ) (v o : ℝ), 0 ≤ v →
  (∀ i ∈ s, (1/500 : ℝ) ≤ m i ∧ m i ≤ (1/30 : ℝ)) → (∀ i ∈ s, 0 ≤ w i) →
  Layered.readAt s m w v o (1/150 : ℝ) (8 : ℝ) ≤ (506/25 : ℝ) → (-23/25 : ℝ) ≤ Layered.readAt s m w v o (1/150 : ℝ) (188 : ℝ) →
  (-89/250 : ℝ) ≤ Layered.readAt s m w v o (1/150 : ℝ) (584 : ℝ) →
  (40 : ℝ) ≤ (∑ i ∈ s, w i * Layered.dropAt (584 : ℝ) (m i)) →
  ∀ a b c g : ℝ,
  |Transfer.signal (Real.exp (-(200 : ℝ) * (1/500 : ℝ))) (Real.exp (-(200 : ℝ) * (1/30 : ℝ))) (Real.exp (-(200 : ℝ) * (1/150 : ℝ))) a b c (g*conversion*v) 0 - (-7/250 : ℝ)| ≤ (271/500 : ℝ) →
  |Transfer.signal (Real.exp (-(200 : ℝ) * (1/500 : ℝ))) (Real.exp (-(200 : ℝ) * (1/30 : ℝ))) (Real.exp (-(200 : ℝ) * (1/150 : ℝ))) a b c (g*conversion*v) 1 - (-13/250 : ℝ)| ≤ (73/250 : ℝ) →
  |Transfer.signal (Real.exp (-(200 : ℝ) * (1/500 : ℝ))) (Real.exp (-(200 : ℝ) * (1/30 : ℝ))) (Real.exp (-(200 : ℝ) * (1/150 : ℝ))) a b c (g*conversion*v) 2 - (23/200 : ℝ)| ≤ (141/500 : ℝ) →
  |Transfer.signal (Real.exp (-(200 : ℝ) * (1/500 : ℝ))) (Real.exp (-(200 : ℝ) * (1/30 : ℝ))) (Real.exp (-(200 : ℝ) * (1/150 : ℝ))) a b c (g*conversion*v) 3 - (-13/250 : ℝ)| ≤ (189/500 : ℝ) →
  |g| < (587/20000 : ℝ)

private theorem check7 : claim7 := by
  unfold claim7
  intro s m w v o hv hm hw hx hy hz level a b c g h0 h1 h2 h3
  apply lt_of_not_ge
  intro hg
  have lower := check6 s m w v o hv hm hw hx hy hz level
  have hk := le_trans check5 (le_abs_self conversion)
  have upperBound := check4 a b c (g*conversion*v) h0 h1 h2 h3
  exact Transfer.incompatible lower upperBound hg hk (by norm_num) (by norm_num) (by norm_num)

theorem constraints : claim0 ∧ claim1 ∧ claim2 ∧ claim3 ∧ claim4 ∧ claim5 ∧ claim6 ∧ claim7 :=
  ⟨check0, check1, check2, check3, check4, check5, check6, check7⟩

end Generated
#print axioms Generated.constraints
