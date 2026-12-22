-- Exact claims about the compiled inequalities over real coefficients.
-- Physical assumptions, the data and construction of the matrix are external.
import PhysicsCAS.Layered
open Layered

namespace Generated
set_option maxHeartbeats 12000000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ (s : Finset ℕ) (m w : ℕ → ℝ) (v o : ℝ),
  (∀ i ∈ s, 0 < m i) → (∀ i ∈ s, 0 ≤ w i) →
  |Layered.readAt s m w v o (1/100 : ℝ) (0 : ℝ) - (0 : ℝ)| ≤ (0 : ℝ) →
  |Layered.readAt s m w v o (1/100 : ℝ) (30 : ℝ) - (1 : ℝ)| ≤ (0 : ℝ) →
  |Layered.readAt s m w v o (1/100 : ℝ) (70 : ℝ) - (0 : ℝ)| ≤ (0 : ℝ) →
  |Layered.readAt s m w v o (1/100 : ℝ) (120 : ℝ) - (0 : ℝ)| ≤ (0 : ℝ) →
  False

private theorem check0 : claim0 := by
  unfold claim0
  intro s m w v o hm hw h0 h1 h2 h3
  have h := Layered.compatible (M:=(1/100 : ℝ)) (b:=(30 : ℝ)) (c:=(70 : ℝ)) (d:=(120 : ℝ)) s m w v o
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hm hw
    (0 : ℝ) (1 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) (0 : ℝ) h0 h1 h2 h3
  have b0 : Box (Real.exp (9/20 : ℝ)) (19603902318627/12500000000000 : ℝ) (156831218549017/100000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(9/20 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b1 := Box.double (l:=(61490077778923/25000000000000 : ℝ)) (u:=(15372519444731/6250000000000 : ℝ)) (y:=(9/10 : ℝ)) b0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b2 : Box (Real.exp (((120 : ℝ) - (30 : ℝ)) * (1/100 : ℝ))) (61490077778923/25000000000000 : ℝ) (15372519444731/6250000000000 : ℝ) := by
    rw [show ((120 : ℝ) - (30 : ℝ)) * (1/100 : ℝ) = (9/10 : ℝ) by norm_num]
    exact b1
  have b3 := Box.mul (l:=(184470233336769/2500000000000 : ℝ)) (u:=(46117558334193/625000000000 : ℝ)) (Box.exactVal (30 : ℝ)) b2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b4 : Box (Real.exp (-3/10 : ℝ)) (74081822068171/100000000000000 : ℝ) (18520455517043/25000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-3/10 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b5 := Box.double (l:=(54881163609401/100000000000000 : ℝ)) (u:=(54881163609403/100000000000000 : ℝ)) (y:=(-3/5 : ℝ)) b4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b6 := Box.double (l:=(15059710595609/50000000000000 : ℝ)) (u:=(30119421191221/100000000000000 : ℝ)) (y:=(-6/5 : ℝ)) b5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b7 : Box (Real.exp (-(120 : ℝ) * (1/100 : ℝ))) (15059710595609/50000000000000 : ℝ) (30119421191221/100000000000000 : ℝ) := by
    rw [show -(120 : ℝ) * (1/100 : ℝ) = (-6/5 : ℝ) by norm_num]
    exact b6
  have b8 := Box.sub (l:=(69880578808779/100000000000000 : ℝ)) (u:=(34940289404391/50000000000000 : ℝ)) (Box.exactVal (1 : ℝ)) b7 (by norm_num) (by norm_num)
  have b9 := Box.mul (l:=(2578177335712787/50000000000000 : ℝ)) (u:=(5156354671425881/100000000000000 : ℝ)) b3 b8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b10 : Box (Real.exp (-3/10 : ℝ)) (74081822068171/100000000000000 : ℝ) (18520455517043/25000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-3/10 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b11 : Box (Real.exp (-(30 : ℝ) * (1/100 : ℝ))) (74081822068171/100000000000000 : ℝ) (18520455517043/25000000000000 : ℝ) := by
    rw [show -(30 : ℝ) * (1/100 : ℝ) = (-3/10 : ℝ) by norm_num]
    exact b10
  have b12 := Box.sub (l:=(6479544482957/25000000000000 : ℝ)) (u:=(25918177931829/100000000000000 : ℝ)) (Box.exactVal (1 : ℝ)) b11 (by norm_num) (by norm_num)
  have b13 := Box.mul (l:=(19438633448871/625000000000 : ℝ)) (u:=(77754533795487/2500000000000 : ℝ)) (Box.exactVal (120 : ℝ)) b12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b14 := Box.sub (l:=(1023086659803047/50000000000000 : ℝ)) (u:=(2046173319606521/100000000000000 : ℝ)) b9 b13 (by norm_num) (by norm_num)
  have b15 : Box (Real.exp (1/2 : ℝ)) (41218031767503/25000000000000 : ℝ) (164872127070013/100000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(1/2 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b16 : Box (Real.exp (((120 : ℝ) - (70 : ℝ)) * (1/100 : ℝ))) (41218031767503/25000000000000 : ℝ) (164872127070013/100000000000000 : ℝ) := by
    rw [show ((120 : ℝ) - (70 : ℝ)) * (1/100 : ℝ) = (1/2 : ℝ) by norm_num]
    exact b15
  have b17 := Box.mul (l:=(288526222372521/2500000000000 : ℝ)) (u:=(1154104889490091/10000000000000 : ℝ)) (Box.exactVal (70 : ℝ)) b16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b18 := Box.mul (l:=(8064951768360899/100000000000000 : ℝ)) (u:=(1612990353672259/20000000000000 : ℝ)) b17 b8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b19 : Box (Real.exp (-7/20 : ℝ)) (70468808971871/100000000000000 : ℝ) (2202150280371/3125000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-7/20 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b20 := Box.double (l:=(2482926518957/5000000000000 : ℝ)) (u:=(24829265189571/50000000000000 : ℝ)) (y:=(-7/10 : ℝ)) b19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b21 : Box (Real.exp (-(70 : ℝ) * (1/100 : ℝ))) (2482926518957/5000000000000 : ℝ) (24829265189571/50000000000000 : ℝ) := by
    rw [show -(70 : ℝ) * (1/100 : ℝ) = (-7/10 : ℝ) by norm_num]
    exact b20
  have b22 := Box.sub (l:=(25170734810429/50000000000000 : ℝ)) (u:=(2517073481043/5000000000000 : ℝ)) (Box.exactVal (1 : ℝ)) b21 (by norm_num) (by norm_num)
  have b23 := Box.mul (l:=(75512204431287/1250000000000 : ℝ)) (u:=(7551220443129/125000000000 : ℝ)) (Box.exactVal (120 : ℝ)) b22 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b24 := Box.sub (l:=(2023975413857699/100000000000000 : ℝ)) (u:=(404795082771667/20000000000000 : ℝ)) b18 b23 (by norm_num) (by norm_num)
  have b25 := Box.div (l:=(101096747796231/100000000000000 : ℝ)) (u:=(20219349559257/20000000000000 : ℝ)) b14 b24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b26 := Box.div (l:=(7417848670873/20000000000000 : ℝ)) (u:=(37089243354369/100000000000000 : ℝ)) b12 b8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b27 := Box.div (l:=(72039285419501/100000000000000 : ℝ)) (u:=(18009821354877/25000000000000 : ℝ)) b22 b8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b28 := Box.mul (l:=(72829374694759/100000000000000 : ℝ)) (u:=(36414687347403/50000000000000 : ℝ)) b25 b27 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b29 := Box.sub (l:=(-35740131340441/100000000000000 : ℝ)) (u:=(-3574013134039/10000000000000 : ℝ)) b26 b28 (by norm_num) (by norm_num)
  have b30 := Box.sub (l:=(-219349559257/20000000000000 : ℝ)) (u:=(-1096747796231/100000000000000 : ℝ)) (Box.exactVal (1 : ℝ)) b25 (by norm_num) (by norm_num)
  have b31 := Box.sub (l:=(6928676708821/20000000000000 : ℝ)) (u:=(3464338354421/10000000000000 : ℝ)) b30 b29 (by norm_num) (by norm_num)
  have b32 := Box.times (l:=(0 : ℝ)) (u:=(0 : ℝ)) b31 (0 : ℝ) (by norm_num) (by norm_num)
  have b33 := Box.times (l:=(0 : ℝ)) (u:=(0 : ℝ)) (Box.absPos b31 (by norm_num)) (0 : ℝ) (by norm_num) (by norm_num)
  have b34 := Box.add (l:=(0 : ℝ)) (u:=(0 : ℝ)) b32 b33 (by norm_num) (by norm_num)
  have b35 := Box.absNeg (l:=(1 : ℝ)) (u:=(1 : ℝ)) (Box.exactVal (-1 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have b36 := Box.times (l:=(-1 : ℝ)) (u:=(-1 : ℝ)) (Box.exactVal (-1 : ℝ)) (1 : ℝ) (by norm_num) (by norm_num)
  have b37 := Box.times (l:=(0 : ℝ)) (u:=(0 : ℝ)) b35 (0 : ℝ) (by norm_num) (by norm_num)
  have b38 := Box.add (l:=(-1 : ℝ)) (u:=(-1 : ℝ)) b36 b37 (by norm_num) (by norm_num)
  have b39 := Box.times (l:=(0 : ℝ)) (u:=(0 : ℝ)) b25 (0 : ℝ) (by norm_num) (by norm_num)
  have b40 := Box.times (l:=(0 : ℝ)) (u:=(0 : ℝ)) (Box.absPos b25 (by norm_num)) (0 : ℝ) (by norm_num) (by norm_num)
  have b41 := Box.add (l:=(0 : ℝ)) (u:=(0 : ℝ)) b39 b40 (by norm_num) (by norm_num)
  have b42 := Box.absNeg (l:=(3574013134039/10000000000000 : ℝ)) (u:=(35740131340441/100000000000000 : ℝ)) b29 (by norm_num) (by norm_num) (by norm_num)
  have b43 := Box.times (l:=(0 : ℝ)) (u:=(0 : ℝ)) b29 (0 : ℝ) (by norm_num) (by norm_num)
  have b44 := Box.times (l:=(0 : ℝ)) (u:=(0 : ℝ)) b42 (0 : ℝ) (by norm_num) (by norm_num)
  have b45 := Box.add (l:=(0 : ℝ)) (u:=(0 : ℝ)) b43 b44 (by norm_num) (by norm_num)
  have b46 := Box.add (l:=(-1 : ℝ)) (u:=(-1 : ℝ)) b34 b38 (by norm_num) (by norm_num)
  have b47 := Box.add (l:=(-1 : ℝ)) (u:=(-1 : ℝ)) b46 b41 (by norm_num) (by norm_num)
  have b48 := Box.add (l:=(-1 : ℝ)) (u:=(-1 : ℝ)) b47 b45 (by norm_num) (by norm_num)
  exact (Box.negative b48 (by norm_num)).not_ge h

theorem constraints : claim0 :=
  check0

end Generated
#print axioms Generated.constraints
