-- Exact claims about the compiled inequalities over real coefficients.
-- Physical assumptions, the data and construction of the matrix are external.
import PhysicsCAS.Mixtures
open Layered

namespace Generated
set_option maxHeartbeats 14000000
set_option linter.unusedVariables false

def claim0 : Prop :=
  ∀ (s : Finset ℕ) (m w : ℕ → ℝ) (v o : ℝ), 0 ≤ v →
  (∀ i ∈ s, (1/500 : ℝ) ≤ m i ∧ m i ≤ (1/30 : ℝ)) → (∀ i ∈ s, 0 ≤ w i) →
  Layered.readAt s m w v o (1/150 : ℝ) (8 : ℝ) ≤ (506/25 : ℝ) → (-23/25 : ℝ) ≤ Layered.readAt s m w v o (1/150 : ℝ) (188 : ℝ) →
  (-89/250 : ℝ) ≤ Layered.readAt s m w v o (1/150 : ℝ) (584 : ℝ) →
  (40 : ℝ) ≤ (∑ i ∈ s, w i * Layered.dropAt (584 : ℝ) (m i)) →
  (1187441/100000 : ℝ) < v

private theorem check0 : claim0 := by
  unfold claim0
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

private theorem sample0 : (-56/5 : ℝ) ≤ (67026600765709/10000000000000 : ℝ) * Real.exp (-(1/500 : ℝ) * (0 : ℝ)) +
      (35381788885607/1000000000000 : ℝ) * Real.exp (-(1/30 : ℝ) * (0 : ℝ)) - (59372078617261/5000000000000 : ℝ) * Real.exp (-(1/150 : ℝ) * (0 : ℝ)) +
      (-4396960663087/2000000000000 : ℝ) ∧ (67026600765709/10000000000000 : ℝ) * Real.exp (-(1/500 : ℝ) * (0 : ℝ)) + (35381788885607/1000000000000 : ℝ) * Real.exp (-(1/30 : ℝ) * (0 : ℝ)) -
      (59372078617261/5000000000000 : ℝ) * Real.exp (-(1/150 : ℝ) * (0 : ℝ)) + (-4396960663087/2000000000000 : ℝ) ≤ (156/5 : ℝ) := by
  simp only [mul_zero, Real.exp_zero, mul_one]
  have b0 := Box.add (l:=(420844489621779/10000000000000 : ℝ)) (u:=(420844489621779/10000000000000 : ℝ)) (Box.exactVal (67026600765709/10000000000000 : ℝ)) (Box.exactVal (35381788885607/1000000000000 : ℝ)) (by norm_num) (by norm_num)
  have b1 := Box.sub (l:=(302100332387257/10000000000000 : ℝ)) (u:=(302100332387257/10000000000000 : ℝ)) b0 (Box.exactVal (59372078617261/5000000000000 : ℝ)) (by norm_num) (by norm_num)
  have b2 := Box.add (l:=(140057764535911/5000000000000 : ℝ)) (u:=(140057764535911/5000000000000 : ℝ)) b1 (Box.exactVal (-4396960663087/2000000000000 : ℝ)) (by norm_num) (by norm_num)
  exact ⟨le_trans (by norm_num) b2.1, le_trans b2.2 (by norm_num)⟩

private theorem sample1 : (-67/5 : ℝ) ≤ (67026600765709/10000000000000 : ℝ) * Real.exp (-(1/500 : ℝ) * (4 : ℝ)) +
      (35381788885607/1000000000000 : ℝ) * Real.exp (-(1/30 : ℝ) * (4 : ℝ)) - (59372078617261/5000000000000 : ℝ) * Real.exp (-(1/150 : ℝ) * (4 : ℝ)) +
      (-4396960663087/2000000000000 : ℝ) ∧ (67026600765709/10000000000000 : ℝ) * Real.exp (-(1/500 : ℝ) * (4 : ℝ)) + (35381788885607/1000000000000 : ℝ) * Real.exp (-(1/30 : ℝ) * (4 : ℝ)) -
      (59372078617261/5000000000000 : ℝ) * Real.exp (-(1/150 : ℝ) * (4 : ℝ)) + (-4396960663087/2000000000000 : ℝ) ≤ (123/5 : ℝ) := by
  have b0 : Box (Real.exp (-1/125 : ℝ)) (49601595741853/50000000000000 : ℝ) (99203191483707/100000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-1/125 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b1 : Box (Real.exp (-(1/500 : ℝ) * (4 : ℝ))) (49601595741853/50000000000000 : ℝ) (99203191483707/100000000000000 : ℝ) := by
    rw [show -(1/500 : ℝ) * (4 : ℝ) = (-1/125 : ℝ) by norm_num]
    exact b0
  have b2 := Box.mul (l:=(332462635513127/50000000000000 : ℝ)) (u:=(332462635513131/50000000000000 : ℝ)) (Box.exactVal (67026600765709/10000000000000 : ℝ)) b1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b3 : Box (Real.exp (-2/15 : ℝ)) (43758665952147/50000000000000 : ℝ) (17503466380859/20000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-2/15 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b4 : Box (Real.exp (-(1/30 : ℝ) * (4 : ℝ))) (43758665952147/50000000000000 : ℝ) (17503466380859/20000000000000 : ℝ) := by
    rw [show -(1/30 : ℝ) * (4 : ℝ) = (-2/15 : ℝ) by norm_num]
    exact b3
  have b5 := Box.mul (l:=(193532485079333/6250000000000 : ℝ)) (u:=(774129940317341/25000000000000 : ℝ)) (Box.exactVal (35381788885607/1000000000000 : ℝ)) b4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b6 := Box.add (l:=(1880722516147791/50000000000000 : ℝ)) (u:=(1880722516147813/50000000000000 : ℝ)) b2 b5 (by norm_num) (by norm_num)
  have b7 : Box (Real.exp (-2/75 : ℝ)) (48684287467657/50000000000000 : ℝ) (19473714987063/20000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-2/75 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b8 : Box (Real.exp (-(1/150 : ℝ) * (4 : ℝ))) (48684287467657/50000000000000 : ℝ) (19473714987063/20000000000000 : ℝ) := by
    rw [show -(1/150 : ℝ) * (4 : ℝ) = (-2/75 : ℝ) by norm_num]
    exact b7
  have b9 := Box.mul (l:=(578097468591013/50000000000000 : ℝ)) (u:=(1156194937182039/100000000000000 : ℝ)) (Box.exactVal (59372078617261/5000000000000 : ℝ)) b8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b10 := Box.sub (l:=(2605250095113543/100000000000000 : ℝ)) (u:=(814140654723/31250000000 : ℝ)) b6 b9 (by norm_num) (by norm_num)
  have b11 := Box.add (l:=(2385402061959193/100000000000000 : ℝ)) (u:=(9541608247837/400000000000 : ℝ)) b10 (Box.exactVal (-4396960663087/2000000000000 : ℝ)) (by norm_num) (by norm_num)
  exact ⟨le_trans (by norm_num) b11.1, le_trans b11.2 (by norm_num)⟩

private theorem sample2 : (-349/25 : ℝ) ≤ (67026600765709/10000000000000 : ℝ) * Real.exp (-(1/500 : ℝ) * (8 : ℝ)) +
      (35381788885607/1000000000000 : ℝ) * Real.exp (-(1/30 : ℝ) * (8 : ℝ)) - (59372078617261/5000000000000 : ℝ) * Real.exp (-(1/150 : ℝ) * (8 : ℝ)) +
      (-4396960663087/2000000000000 : ℝ) ∧ (67026600765709/10000000000000 : ℝ) * Real.exp (-(1/500 : ℝ) * (8 : ℝ)) + (35381788885607/1000000000000 : ℝ) * Real.exp (-(1/30 : ℝ) * (8 : ℝ)) -
      (59372078617261/5000000000000 : ℝ) * Real.exp (-(1/150 : ℝ) * (8 : ℝ)) + (-4396960663087/2000000000000 : ℝ) ≤ (506/25 : ℝ) := by
  have b0 : Box (Real.exp (-2/125 : ℝ)) (12301591500691/12500000000000 : ℝ) (98412732005529/100000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-2/125 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b1 : Box (Real.exp (-(1/500 : ℝ) * (8 : ℝ))) (12301591500691/12500000000000 : ℝ) (98412732005529/100000000000000 : ℝ) := by
    rw [show -(1/500 : ℝ) * (8 : ℝ) = (-2/125 : ℝ) by norm_num]
    exact b0
  have b2 := Box.mul (l:=(659627089839723/100000000000000 : ℝ)) (u:=(659627089839731/100000000000000 : ℝ)) (Box.exactVal (67026600765709/10000000000000 : ℝ)) b1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b3 : Box (Real.exp (-4/15 : ℝ)) (4787052114779/6250000000000 : ℝ) (15318566767293/20000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-4/15 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b4 : Box (Real.exp (-(1/30 : ℝ) * (8 : ℝ))) (4787052114779/6250000000000 : ℝ) (15318566767293/20000000000000 : ℝ) := by
    rw [show -(1/30 : ℝ) * (8 : ℝ) = (-4/15 : ℝ) by norm_num]
    exact b3
  have b5 := Box.mul (l:=(541998295390429/20000000000000 : ℝ)) (u:=(1354995738476091/50000000000000 : ℝ)) (Box.exactVal (35381788885607/1000000000000 : ℝ)) b4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b6 := Box.add (l:=(842404641697967/25000000000000 : ℝ)) (u:=(3369618566791913/100000000000000 : ℝ)) b2 b5 (by norm_num) (by norm_num)
  have b7 : Box (Real.exp (-4/75 : ℝ)) (94806393849339/100000000000000 : ℝ) (4740319692467/5000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-4/75 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b8 : Box (Real.exp (-(1/150 : ℝ) * (8 : ℝ))) (94806393849339/100000000000000 : ℝ) (4740319692467/5000000000000 : ℝ) := by
    rw [show -(1/150 : ℝ) * (8 : ℝ) = (-4/75 : ℝ) by norm_num]
    exact b7
  have b9 := Box.mul (l:=(140721316726049/12500000000000 : ℝ)) (u:=(225154106761681/20000000000000 : ℝ)) (Box.exactVal (59372078617261/5000000000000 : ℝ)) b8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b10 := Box.sub (l:=(2243848032983463/100000000000000 : ℝ)) (u:=(2243848032983521/100000000000000 : ℝ)) b6 b9 (by norm_num) (by norm_num)
  have b11 := Box.add (l:=(2023999999829113/100000000000000 : ℝ)) (u:=(2023999999829171/100000000000000 : ℝ)) b10 (Box.exactVal (-4396960663087/2000000000000 : ℝ)) (by norm_num) (by norm_num)
  exact ⟨le_trans (by norm_num) b11.1, le_trans b11.2 (by norm_num)⟩

private theorem sample3 : (-1269/100 : ℝ) ≤ (67026600765709/10000000000000 : ℝ) * Real.exp (-(1/500 : ℝ) * (18 : ℝ)) +
      (35381788885607/1000000000000 : ℝ) * Real.exp (-(1/30 : ℝ) * (18 : ℝ)) - (59372078617261/5000000000000 : ℝ) * Real.exp (-(1/150 : ℝ) * (18 : ℝ)) +
      (-4396960663087/2000000000000 : ℝ) ∧ (67026600765709/10000000000000 : ℝ) * Real.exp (-(1/500 : ℝ) * (18 : ℝ)) + (35381788885607/1000000000000 : ℝ) * Real.exp (-(1/30 : ℝ) * (18 : ℝ)) -
      (59372078617261/5000000000000 : ℝ) * Real.exp (-(1/150 : ℝ) * (18 : ℝ)) + (-4396960663087/2000000000000 : ℝ) ≤ (1391/100 : ℝ) := by
  have b0 : Box (Real.exp (-9/250 : ℝ)) (12058003668539/12500000000000 : ℝ) (96464029348313/100000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-9/250 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b1 : Box (Real.exp (-(1/500 : ℝ) * (18 : ℝ))) (12058003668539/12500000000000 : ℝ) (96464029348313/100000000000000 : ℝ) := by
    rw [show -(1/500 : ℝ) * (18 : ℝ) = (-9/250 : ℝ) by norm_num]
    exact b0
  have b2 := Box.mul (l:=(323282799169047/50000000000000 : ℝ)) (u:=(323282799169051/50000000000000 : ℝ)) (Box.exactVal (67026600765709/10000000000000 : ℝ)) b1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b3 : Box (Real.exp (-3/10 : ℝ)) (74081822068171/100000000000000 : ℝ) (18520455517043/25000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-3/10 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b4 := Box.double (l:=(54881163609401/100000000000000 : ℝ)) (u:=(54881163609403/100000000000000 : ℝ)) (y:=(-3/5 : ℝ)) b3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b5 : Box (Real.exp (-(1/30 : ℝ) * (18 : ℝ))) (54881163609401/100000000000000 : ℝ) (54881163609403/100000000000000 : ℝ) := by
    rw [show -(1/30 : ℝ) * (18 : ℝ) = (-3/5 : ℝ) by norm_num]
    exact b4
  have b6 := Box.mul (l:=(1941793744624283/100000000000000 : ℝ)) (u:=(388358748924871/20000000000000 : ℝ)) (Box.exactVal (35381788885607/1000000000000 : ℝ)) b5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b7 := Box.add (l:=(2588359342962377/100000000000000 : ℝ)) (u:=(2588359342962457/100000000000000 : ℝ)) b2 b6 (by norm_num) (by norm_num)
  have b8 : Box (Real.exp (-3/25 : ℝ)) (17738408734343/20000000000000 : ℝ) (22173010917929/25000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-3/25 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b9 : Box (Real.exp (-(1/150 : ℝ) * (18 : ℝ))) (17738408734343/20000000000000 : ℝ) (22173010917929/25000000000000 : ℝ) := by
    rw [show -(1/150 : ℝ) * (18 : ℝ) = (-3/25 : ℝ) by norm_num]
    exact b8
  have b10 := Box.mul (l:=(1053166197920521/100000000000000 : ℝ)) (u:=(526583098960267/50000000000000 : ℝ)) (Box.exactVal (59372078617261/5000000000000 : ℝ)) b9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b11 := Box.sub (l:=(1535193145041843/100000000000000 : ℝ)) (u:=(95949571565121/6250000000000 : ℝ)) b7 b10 (by norm_num) (by norm_num)
  have b12 := Box.add (l:=(1315345111887493/100000000000000 : ℝ)) (u:=(657672555943793/50000000000000 : ℝ)) b11 (Box.exactVal (-4396960663087/2000000000000 : ℝ)) (by norm_num) (by norm_num)
  exact ⟨le_trans (by norm_num) b12.1, le_trans b12.2 (by norm_num)⟩

private theorem sample4 : (-1121/100 : ℝ) ≤ (67026600765709/10000000000000 : ℝ) * Real.exp (-(1/500 : ℝ) * (28 : ℝ)) +
      (35381788885607/1000000000000 : ℝ) * Real.exp (-(1/30 : ℝ) * (28 : ℝ)) - (59372078617261/5000000000000 : ℝ) * Real.exp (-(1/150 : ℝ) * (28 : ℝ)) +
      (-4396960663087/2000000000000 : ℝ) ∧ (67026600765709/10000000000000 : ℝ) * Real.exp (-(1/500 : ℝ) * (28 : ℝ)) + (35381788885607/1000000000000 : ℝ) * Real.exp (-(1/30 : ℝ) * (28 : ℝ)) -
      (59372078617261/5000000000000 : ℝ) * Real.exp (-(1/150 : ℝ) * (28 : ℝ)) + (-4396960663087/2000000000000 : ℝ) ≤ (979/100 : ℝ) := by
  have b0 : Box (Real.exp (-7/125 : ℝ)) (94553913589039/100000000000000 : ℝ) (1181923919863/1250000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-7/125 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b1 : Box (Real.exp (-(1/500 : ℝ) * (28 : ℝ))) (94553913589039/100000000000000 : ℝ) (1181923919863/1250000000000 : ℝ) := by
    rw [show -(1/500 : ℝ) * (28 : ℝ) = (-7/125 : ℝ) by norm_num]
    exact b0
  have b2 := Box.mul (l:=(316881370848393/50000000000000 : ℝ)) (u:=(316881370848397/50000000000000 : ℝ)) (Box.exactVal (67026600765709/10000000000000 : ℝ)) b1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b3 : Box (Real.exp (-7/15 : ℝ)) (12541781705461/20000000000000 : ℝ) (31354454263653/50000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-7/15 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b4 := Box.double (l:=(39324072086859/100000000000000 : ℝ)) (u:=(39324072086861/100000000000000 : ℝ)) (y:=(-14/15 : ℝ)) b3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b5 : Box (Real.exp (-(1/30 : ℝ) * (28 : ℝ))) (39324072086859/100000000000000 : ℝ) (39324072086861/100000000000000 : ℝ) := by
    rw [show -(1/30 : ℝ) * (28 : ℝ) = (-14/15 : ℝ) by norm_num]
    exact b4
  have b6 := Box.mul (l:=(347839004174909/25000000000000 : ℝ)) (u:=(1391356016699707/100000000000000 : ℝ)) (Box.exactVal (35381788885607/1000000000000 : ℝ)) b5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b7 := Box.add (l:=(1012559379198211/50000000000000 : ℝ)) (u:=(2025118758396501/100000000000000 : ℝ)) b2 b6 (by norm_num) (by norm_num)
  have b8 : Box (Real.exp (-14/75 : ℝ)) (82972026371619/100000000000000 : ℝ) (4148601318581/5000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-14/75 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b9 : Box (Real.exp (-(1/150 : ℝ) * (28 : ℝ))) (82972026371619/100000000000000 : ℝ) (4148601318581/5000000000000 : ℝ) := by
    rw [show -(1/150 : ℝ) * (28 : ℝ) = (-14/75 : ℝ) by norm_num]
    exact b8
  have b10 := Box.mul (l:=(985244334553843/100000000000000 : ℝ)) (u:=(3848610681851/390625000000 : ℝ)) (Box.exactVal (59372078617261/5000000000000 : ℝ)) b9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b11 := Box.sub (l:=(519937211921283/50000000000000 : ℝ)) (u:=(519937211921329/50000000000000 : ℝ)) b7 b10 (by norm_num) (by norm_num)
  have b12 := Box.add (l:=(102503298836027/12500000000000 : ℝ)) (u:=(205006597672077/25000000000000 : ℝ)) b11 (Box.exactVal (-4396960663087/2000000000000 : ℝ)) (by norm_num) (by norm_num)
  exact ⟨le_trans (by norm_num) b12.1, le_trans b12.2 (by norm_num)⟩

private theorem sample5 : (-229/25 : ℝ) ≤ (67026600765709/10000000000000 : ℝ) * Real.exp (-(1/500 : ℝ) * (38 : ℝ)) +
      (35381788885607/1000000000000 : ℝ) * Real.exp (-(1/30 : ℝ) * (38 : ℝ)) - (59372078617261/5000000000000 : ℝ) * Real.exp (-(1/150 : ℝ) * (38 : ℝ)) +
      (-4396960663087/2000000000000 : ℝ) ∧ (67026600765709/10000000000000 : ℝ) * Real.exp (-(1/500 : ℝ) * (38 : ℝ)) + (35381788885607/1000000000000 : ℝ) * Real.exp (-(1/30 : ℝ) * (38 : ℝ)) -
      (59372078617261/5000000000000 : ℝ) * Real.exp (-(1/150 : ℝ) * (38 : ℝ)) + (-4396960663087/2000000000000 : ℝ) ≤ (191/25 : ℝ) := by
  have b0 : Box (Real.exp (-19/250 : ℝ)) (46340810327969/50000000000000 : ℝ) (92681620655939/100000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-19/250 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b1 : Box (Real.exp (-(1/500 : ℝ) * (38 : ℝ))) (46340810327969/50000000000000 : ℝ) (92681620655939/100000000000000 : ℝ) := by
    rw [show -(1/500 : ℝ) * (38 : ℝ) = (-19/250 : ℝ) by norm_num]
    exact b0
  have b2 := Box.mul (l:=(155303349650611/25000000000000 : ℝ)) (u:=(155303349650613/25000000000000 : ℝ)) (Box.exactVal (67026600765709/10000000000000 : ℝ)) b1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b3 : Box (Real.exp (-19/60 : ℝ)) (72857357251139/100000000000000 : ℝ) (3642867862557/5000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-19/60 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b4 := Box.double (l:=(265409725281/500000000000 : ℝ)) (u:=(53081945056203/100000000000000 : ℝ)) (y:=(-19/30 : ℝ)) b3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b5 := Box.double (l:=(14088464454747/50000000000000 : ℝ)) (u:=(14088464454749/50000000000000 : ℝ)) (y:=(-19/15 : ℝ)) b4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b6 : Box (Real.exp (-(1/30 : ℝ) * (38 : ℝ))) (14088464454747/50000000000000 : ℝ) (14088464454749/50000000000000 : ℝ) := by
    rw [show -(1/30 : ℝ) * (38 : ℝ) = (-19/15 : ℝ) by norm_num]
    exact b5
  have b7 := Box.mul (l:=(996950150120473/100000000000000 : ℝ)) (u:=(199390030024123/20000000000000 : ℝ)) (Box.exactVal (35381788885607/1000000000000 : ℝ)) b6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b8 := Box.add (l:=(1618163548722917/100000000000000 : ℝ)) (u:=(1618163548723067/100000000000000 : ℝ)) b2 b7 (by norm_num) (by norm_num)
  have b9 : Box (Real.exp (-19/75 : ℝ)) (77620910232877/100000000000000 : ℝ) (38810455116439/50000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-19/75 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b10 : Box (Real.exp (-(1/150 : ℝ) * (38 : ℝ))) (77620910232877/100000000000000 : ℝ) (38810455116439/50000000000000 : ℝ) := by
    rw [show -(1/150 : ℝ) * (38 : ℝ) = (-19/75 : ℝ) by norm_num]
    exact b9
  have b11 := Box.mul (l:=(460851478468973/50000000000000 : ℝ)) (u:=(921702956937959/100000000000000 : ℝ)) (Box.exactVal (59372078617261/5000000000000 : ℝ)) b10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b12 := Box.sub (l:=(348230295892479/50000000000000 : ℝ)) (u:=(696460591785121/100000000000000 : ℝ)) b8 b11 (by norm_num) (by norm_num)
  have b13 := Box.add (l:=(29788284914413/6250000000000 : ℝ)) (u:=(476612558630771/100000000000000 : ℝ)) b12 (Box.exactVal (-4396960663087/2000000000000 : ℝ)) (by norm_num) (by norm_num)
  exact ⟨le_trans (by norm_num) b13.1, le_trans b13.2 (by norm_num)⟩

private theorem sample6 : (-77/20 : ℝ) ≤ (67026600765709/10000000000000 : ℝ) * Real.exp (-(1/500 : ℝ) * (88 : ℝ)) +
      (35381788885607/1000000000000 : ℝ) * Real.exp (-(1/30 : ℝ) * (88 : ℝ)) - (59372078617261/5000000000000 : ℝ) * Real.exp (-(1/150 : ℝ) * (88 : ℝ)) +
      (-4396960663087/2000000000000 : ℝ) ∧ (67026600765709/10000000000000 : ℝ) * Real.exp (-(1/500 : ℝ) * (88 : ℝ)) + (35381788885607/1000000000000 : ℝ) * Real.exp (-(1/30 : ℝ) * (88 : ℝ)) -
      (59372078617261/5000000000000 : ℝ) * Real.exp (-(1/150 : ℝ) * (88 : ℝ)) + (-4396960663087/2000000000000 : ℝ) ≤ (11/4 : ℝ) := by
  have b0 : Box (Real.exp (-22/125 : ℝ)) (83861798333707/100000000000000 : ℝ) (20965449583427/25000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-22/125 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b1 : Box (Real.exp (-(1/500 : ℝ) * (88 : ℝ))) (83861798333707/100000000000000 : ℝ) (20965449583427/25000000000000 : ℝ) := by
    rw [show -(1/500 : ℝ) * (88 : ℝ) = (-22/125 : ℝ) by norm_num]
    exact b0
  have b2 := Box.mul (l:=(562097127640777/100000000000000 : ℝ)) (u:=(112419425528157/20000000000000 : ℝ)) (Box.exactVal (67026600765709/10000000000000 : ℝ)) b1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b3 : Box (Real.exp (-11/30 : ℝ)) (17326015502161/25000000000000 : ℝ) (13860812401729/20000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-11/30 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b4 := Box.double (l:=(48030530108979/100000000000000 : ℝ)) (u:=(24015265054491/50000000000000 : ℝ)) (y:=(-11/15 : ℝ)) b3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b5 := Box.double (l:=(4613863645099/20000000000000 : ℝ)) (u:=(23069318225499/100000000000000 : ℝ)) (y:=(-22/15 : ℝ)) b4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b6 := Box.double (l:=(5321934433891/100000000000000 : ℝ)) (u:=(2660967216947/50000000000000 : ℝ)) (y:=(-44/15 : ℝ)) b5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b7 : Box (Real.exp (-(1/30 : ℝ) * (88 : ℝ))) (5321934433891/100000000000000 : ℝ) (2660967216947/50000000000000 : ℝ) := by
    rw [show -(1/30 : ℝ) * (88 : ℝ) = (-44/15 : ℝ) by norm_num]
    exact b6
  have b8 := Box.mul (l:=(188299560602973/100000000000000 : ℝ)) (u:=(4707489015077/2500000000000 : ℝ)) (Box.exactVal (35381788885607/1000000000000 : ℝ)) b7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b9 := Box.add (l:=(120063470119/16000000000 : ℝ)) (u:=(150079337648773/20000000000000 : ℝ)) b2 b8 (by norm_num) (by norm_num)
  have b10 : Box (Real.exp (-22/75 : ℝ)) (74577350809139/100000000000000 : ℝ) (3728867540457/5000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-22/75 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b11 := Box.double (l:=(55617812537093/100000000000000 : ℝ)) (u:=(6952226567137/12500000000000 : ℝ)) (y:=(-44/75 : ℝ)) b10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b12 : Box (Real.exp (-(1/150 : ℝ) * (88 : ℝ))) (55617812537093/100000000000000 : ℝ) (6952226567137/12500000000000 : ℝ) := by
    rw [show -(1/150 : ℝ) * (88 : ℝ) = (-44/75 : ℝ) by norm_num]
    exact b11
  have b13 := Box.mul (l:=(330214513847237/50000000000000 : ℝ)) (u:=(66042902769451/10000000000000 : ℝ)) (Box.exactVal (59372078617261/5000000000000 : ℝ)) b12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b14 := Box.sub (l:=(2249191513731/2500000000000 : ℝ)) (u:=(89967660549391/100000000000000 : ℝ)) b9 b13 (by norm_num) (by norm_num)
  have b15 := Box.add (l:=(-12988037260511/10000000000000 : ℝ)) (u:=(-129880372604959/100000000000000 : ℝ)) b14 (Box.exactVal (-4396960663087/2000000000000 : ℝ)) (by norm_num) (by norm_num)
  exact ⟨le_trans (by norm_num) b15.1, le_trans b15.2 (by norm_num)⟩

private theorem sample7 : (-42/25 : ℝ) ≤ (67026600765709/10000000000000 : ℝ) * Real.exp (-(1/500 : ℝ) * (138 : ℝ)) +
      (35381788885607/1000000000000 : ℝ) * Real.exp (-(1/30 : ℝ) * (138 : ℝ)) - (59372078617261/5000000000000 : ℝ) * Real.exp (-(1/150 : ℝ) * (138 : ℝ)) +
      (-4396960663087/2000000000000 : ℝ) ∧ (67026600765709/10000000000000 : ℝ) * Real.exp (-(1/500 : ℝ) * (138 : ℝ)) + (35381788885607/1000000000000 : ℝ) * Real.exp (-(1/30 : ℝ) * (138 : ℝ)) -
      (59372078617261/5000000000000 : ℝ) * Real.exp (-(1/150 : ℝ) * (138 : ℝ)) + (-4396960663087/2000000000000 : ℝ) ≤ (79/50 : ℝ) := by
  have b0 : Box (Real.exp (-69/250 : ℝ)) (18970323269031/25000000000000 : ℝ) (607050344609/800000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-69/250 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b1 : Box (Real.exp (-(1/500 : ℝ) * (138 : ℝ))) (18970323269031/25000000000000 : ℝ) (607050344609/800000000000 : ℝ) := by
    rw [show -(1/500 : ℝ) * (138 : ℝ) = (-69/250 : ℝ) by norm_num]
    exact b0
  have b2 := Box.mul (l:=(63575814207489/12500000000000 : ℝ)) (u:=(508606513659919/100000000000000 : ℝ)) (Box.exactVal (67026600765709/10000000000000 : ℝ)) b1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b3 : Box (Real.exp (-23/80 : ℝ)) (37506828338549/50000000000000 : ℝ) (75013656677099/100000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-23/80 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b4 := Box.double (l:=(11254097376139/20000000000000 : ℝ)) (u:=(56270486880697/100000000000000 : ℝ)) (y:=(-23/40 : ℝ)) b3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b5 := Box.double (l:=(1978979808619/6250000000000 : ℝ)) (u:=(31663676937907/100000000000000 : ℝ)) (y:=(-23/20 : ℝ)) b4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b6 := Box.double (l:=(10025884372279/100000000000000 : ℝ)) (u:=(5012942186141/50000000000000 : ℝ)) (y:=(-23/10 : ℝ)) b5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b7 := Box.double (l:=(1005183574463/100000000000000 : ℝ)) (u:=(15705993351/1562500000000 : ℝ)) (y:=(-23/5 : ℝ)) b6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b8 : Box (Real.exp (-(1/30 : ℝ) * (138 : ℝ))) (1005183574463/100000000000000 : ℝ) (15705993351/1562500000000 : ℝ) := by
    rw [show -(1/30 : ℝ) * (138 : ℝ) = (-23/5 : ℝ) by norm_num]
    exact b7
  have b9 := Box.mul (l:=(35565193022929/100000000000000 : ℝ)) (u:=(17782596511483/50000000000000 : ℝ)) (Box.exactVal (35381788885607/1000000000000 : ℝ)) b8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b10 := Box.add (l:=(544171706682841/100000000000000 : ℝ)) (u:=(108834341336577/20000000000000 : ℝ)) b2 b9 (by norm_num) (by norm_num)
  have b11 : Box (Real.exp (-23/50 : ℝ)) (15782091137673/25000000000000 : ℝ) (63128364550693/100000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-23/50 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b12 := Box.double (l:=(797038082169/2000000000000 : ℝ)) (u:=(9962976027113/25000000000000 : ℝ)) (y:=(-23/25 : ℝ)) b11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b13 : Box (Real.exp (-(1/150 : ℝ) * (138 : ℝ))) (797038082169/2000000000000 : ℝ) (9962976027113/25000000000000 : ℝ) := by
    rw [show -(1/150 : ℝ) * (138 : ℝ) = (-23/25 : ℝ) by norm_num]
    exact b12
  have b14 := Box.mul (l:=(59152259594361/12500000000000 : ℝ)) (u:=(14788064898591/3125000000000 : ℝ)) (Box.exactVal (59372078617261/5000000000000 : ℝ)) b13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b15 := Box.sub (l:=(70953629927929/100000000000000 : ℝ)) (u:=(70953629927997/100000000000000 : ℝ)) b10 b14 (by norm_num) (by norm_num)
  have b16 := Box.add (l:=(-148894403226421/100000000000000 : ℝ)) (u:=(-148894403226353/100000000000000 : ℝ)) b15 (Box.exactVal (-4396960663087/2000000000000 : ℝ)) (by norm_num) (by norm_num)
  exact ⟨le_trans (by norm_num) b16.1, le_trans b16.2 (by norm_num)⟩

private theorem sample8 : (-23/25 : ℝ) ≤ (67026600765709/10000000000000 : ℝ) * Real.exp (-(1/500 : ℝ) * (188 : ℝ)) +
      (35381788885607/1000000000000 : ℝ) * Real.exp (-(1/30 : ℝ) * (188 : ℝ)) - (59372078617261/5000000000000 : ℝ) * Real.exp (-(1/150 : ℝ) * (188 : ℝ)) +
      (-4396960663087/2000000000000 : ℝ) ∧ (67026600765709/10000000000000 : ℝ) * Real.exp (-(1/500 : ℝ) * (188 : ℝ)) + (35381788885607/1000000000000 : ℝ) * Real.exp (-(1/30 : ℝ) * (188 : ℝ)) -
      (59372078617261/5000000000000 : ℝ) * Real.exp (-(1/150 : ℝ) * (188 : ℝ)) + (-4396960663087/2000000000000 : ℝ) ≤ (26/25 : ℝ) := by
  have b0 : Box (Real.exp (-47/125 : ℝ)) (6866023330423/10000000000000 : ℝ) (68660233304231/100000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-47/125 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b1 : Box (Real.exp (-(1/500 : ℝ) * (188 : ℝ))) (6866023330423/10000000000000 : ℝ) (68660233304231/100000000000000 : ℝ) := by
    rw [show -(1/500 : ℝ) * (188 : ℝ) = (-47/125 : ℝ) by norm_num]
    exact b0
  have b2 := Box.mul (l:=(230103102308153/50000000000000 : ℝ)) (u:=(460206204616313/100000000000000 : ℝ)) (Box.exactVal (67026600765709/10000000000000 : ℝ)) b1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b3 : Box (Real.exp (-47/120 : ℝ)) (8449117327607/12500000000000 : ℝ) (67592938620857/100000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-47/120 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b4 := Box.double (l:=(11422013378507/25000000000000 : ℝ)) (u:=(4568805351403/10000000000000 : ℝ)) (y:=(-47/60 : ℝ)) b3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b5 := Box.double (l:=(10436991169503/50000000000000 : ℝ)) (u:=(20873982339009/100000000000000 : ℝ)) (y:=(-47/30 : ℝ)) b4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b6 := Box.double (l:=(4357231386891/100000000000000 : ℝ)) (u:=(4357231386893/100000000000000 : ℝ)) (y:=(-47/15 : ℝ)) b5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b7 := Box.double (l:=(189854653589/100000000000000 : ℝ)) (u:=(18985465359/10000000000000 : ℝ)) (y:=(-94/15 : ℝ)) b6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b8 : Box (Real.exp (-(1/30 : ℝ) * (188 : ℝ))) (189854653589/100000000000000 : ℝ) (18985465359/10000000000000 : ℝ) := by
    rw [show -(1/30 : ℝ) * (188 : ℝ) = (-94/15 : ℝ) by norm_num]
    exact b7
  have b9 := Box.mul (l:=(1679349318059/25000000000000 : ℝ)) (u:=(419837329517/6250000000000 : ℝ)) (Box.exactVal (35381788885607/1000000000000 : ℝ)) b8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b10 := Box.add (l:=(233461800944271/50000000000000 : ℝ)) (u:=(93384720377717/20000000000000 : ℝ)) b2 b9 (by norm_num) (by norm_num)
  have b11 : Box (Real.exp (-47/150 : ℝ)) (1462012406437/2000000000000 : ℝ) (73100620321851/100000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-47/150 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b12 := Box.double (l:=(6679625864299/12500000000000 : ℝ)) (u:=(10687401382879/20000000000000 : ℝ)) (y:=(-47/75 : ℝ)) b11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b13 := Box.double (l:=(28555137079687/100000000000000 : ℝ)) (u:=(28555137079691/100000000000000 : ℝ)) (y:=(-94/75 : ℝ)) b12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b14 : Box (Real.exp (-(1/150 : ℝ) * (188 : ℝ))) (28555137079687/100000000000000 : ℝ) (28555137079691/100000000000000 : ℝ) := by
    rw [show -(1/150 : ℝ) * (188 : ℝ) = (-94/75 : ℝ) by norm_num]
    exact b13
  have b15 := Box.mul (l:=(21192223045273/6250000000000 : ℝ)) (u:=(5298055761319/1562500000000 : ℝ)) (Box.exactVal (59372078617261/5000000000000 : ℝ)) b14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b16 := Box.sub (l:=(63924016582063/50000000000000 : ℝ)) (u:=(127848033164217/100000000000000 : ℝ)) b10 b15 (by norm_num) (by norm_num)
  have b17 := Box.add (l:=(-5749999999389/6250000000000 : ℝ)) (u:=(-91999999990133/100000000000000 : ℝ)) b16 (Box.exactVal (-4396960663087/2000000000000 : ℝ)) (by norm_num) (by norm_num)
  exact ⟨le_trans (by norm_num) b17.1, le_trans b17.2 (by norm_num)⟩

private theorem sample9 : (-147/250 : ℝ) ≤ (67026600765709/10000000000000 : ℝ) * Real.exp (-(1/500 : ℝ) * (238 : ℝ)) +
      (35381788885607/1000000000000 : ℝ) * Real.exp (-(1/30 : ℝ) * (238 : ℝ)) - (59372078617261/5000000000000 : ℝ) * Real.exp (-(1/150 : ℝ) * (238 : ℝ)) +
      (-4396960663087/2000000000000 : ℝ) ∧ (67026600765709/10000000000000 : ℝ) * Real.exp (-(1/500 : ℝ) * (238 : ℝ)) + (35381788885607/1000000000000 : ℝ) * Real.exp (-(1/30 : ℝ) * (238 : ℝ)) -
      (59372078617261/5000000000000 : ℝ) * Real.exp (-(1/150 : ℝ) * (238 : ℝ)) + (-4396960663087/2000000000000 : ℝ) ≤ (99/125 : ℝ) := by
  have b0 : Box (Real.exp (-119/250 : ℝ)) (31063174112373/50000000000000 : ℝ) (62126348224747/100000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-119/250 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b1 : Box (Real.exp (-(1/500 : ℝ) * (238 : ℝ))) (31063174112373/50000000000000 : ℝ) (62126348224747/100000000000000 : ℝ) := by
    rw [show -(1/500 : ℝ) * (238 : ℝ) = (-119/250 : ℝ) by norm_num]
    exact b0
  have b2 := Box.mul (l:=(208205896974573/50000000000000 : ℝ)) (u:=(208205896974577/50000000000000 : ℝ)) (Box.exactVal (67026600765709/10000000000000 : ℝ)) b1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b3 : Box (Real.exp (-119/240 : ℝ)) (60906314313801/100000000000000 : ℝ) (30453157156901/50000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-119/240 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b4 := Box.double (l:=(7419158246583/20000000000000 : ℝ)) (u:=(37095791232917/100000000000000 : ℝ)) (y:=(-119/120 : ℝ)) b3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b5 := Box.double (l:=(344024431799/2500000000000 : ℝ)) (u:=(6880488635981/50000000000000 : ℝ)) (y:=(-119/60 : ℝ)) b4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b6 := Box.double (l:=(1893644954793/100000000000000 : ℝ)) (u:=(378728990959/20000000000000 : ℝ)) (y:=(-119/30 : ℝ)) b5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b7 := Box.double (l:=(8964728037/25000000000000 : ℝ)) (u:=(35858912149/100000000000000 : ℝ)) (y:=(-119/15 : ℝ)) b6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b8 : Box (Real.exp (-(1/30 : ℝ) * (238 : ℝ))) (8964728037/25000000000000 : ℝ) (35858912149/100000000000000 : ℝ) := by
    rw [show -(1/30 : ℝ) * (238 : ℝ) = (-119/15 : ℝ) by norm_num]
    exact b7
  have b9 := Box.mul (l:=(158594057411/12500000000000 : ℝ)) (u:=(317188114831/25000000000000 : ℝ)) (Box.exactVal (35381788885607/1000000000000 : ℝ)) b8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b10 := Box.add (l:=(208840273204217/50000000000000 : ℝ)) (u:=(208840273204239/50000000000000 : ℝ)) b2 b9 (by norm_num) (by norm_num)
  have b11 : Box (Real.exp (-119/300 : ℝ)) (67255817433057/100000000000000 : ℝ) (33627908716529/50000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-119/300 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b12 := Box.double (l:=(22616724892943/50000000000000 : ℝ)) (u:=(45233449785889/100000000000000 : ℝ)) (y:=(-119/150 : ℝ)) b11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b13 := Box.double (l:=(10230324897661/50000000000000 : ℝ)) (u:=(10230324897663/50000000000000 : ℝ)) (y:=(-119/75 : ℝ)) b12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b14 : Box (Real.exp (-(1/150 : ℝ) * (238 : ℝ))) (10230324897661/50000000000000 : ℝ) (10230324897663/50000000000000 : ℝ) := by
    rw [show -(1/150 : ℝ) * (238 : ℝ) = (-119/75 : ℝ) by norm_num]
    exact b13
  have b15 := Box.mul (l:=(12147913082081/5000000000000 : ℝ)) (u:=(242958261641669/100000000000000 : ℝ)) (Box.exactVal (59372078617261/5000000000000 : ℝ)) b14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b16 := Box.sub (l:=(34944456953353/20000000000000 : ℝ)) (u:=(87361142383429/50000000000000 : ℝ)) b10 b15 (by norm_num) (by norm_num)
  have b17 := Box.add (l:=(-9025149677517/20000000000000 : ℝ)) (u:=(-11281437096873/25000000000000 : ℝ)) b16 (Box.exactVal (-4396960663087/2000000000000 : ℝ)) (by norm_num) (by norm_num)
  exact ⟨le_trans (by norm_num) b17.1, le_trans b17.2 (by norm_num)⟩

private theorem sample10 : (-419/1000 : ℝ) ≤ (67026600765709/10000000000000 : ℝ) * Real.exp (-(1/500 : ℝ) * (288 : ℝ)) +
      (35381788885607/1000000000000 : ℝ) * Real.exp (-(1/30 : ℝ) * (288 : ℝ)) - (59372078617261/5000000000000 : ℝ) * Real.exp (-(1/150 : ℝ) * (288 : ℝ)) +
      (-4396960663087/2000000000000 : ℝ) ∧ (67026600765709/10000000000000 : ℝ) * Real.exp (-(1/500 : ℝ) * (288 : ℝ)) + (35381788885607/1000000000000 : ℝ) * Real.exp (-(1/30 : ℝ) * (288 : ℝ)) -
      (59372078617261/5000000000000 : ℝ) * Real.exp (-(1/150 : ℝ) * (288 : ℝ)) + (-4396960663087/2000000000000 : ℝ) ≤ (661/1000 : ℝ) := by
  have b0 : Box (Real.exp (-36/125 : ℝ)) (2343004975747/3125000000000 : ℝ) (14995231844781/20000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-36/125 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b1 := Box.double (l:=(28107122259841/50000000000000 : ℝ)) (u:=(14053561129921/25000000000000 : ℝ)) (y:=(-72/125 : ℝ)) b0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b2 : Box (Real.exp (-(1/500 : ℝ) * (288 : ℝ))) (28107122259841/50000000000000 : ℝ) (14053561129921/25000000000000 : ℝ) := by
    rw [show -(1/500 : ℝ) * (288 : ℝ) = (-72/125 : ℝ) by norm_num]
    exact b1
  have b3 := Box.mul (l:=(376784972476667/100000000000000 : ℝ)) (u:=(376784972476681/100000000000000 : ℝ)) (Box.exactVal (67026600765709/10000000000000 : ℝ)) b2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b4 : Box (Real.exp (-3/10 : ℝ)) (74081822068171/100000000000000 : ℝ) (18520455517043/25000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-3/10 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b5 := Box.double (l:=(54881163609401/100000000000000 : ℝ)) (u:=(54881163609403/100000000000000 : ℝ)) (y:=(-3/5 : ℝ)) b4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b6 := Box.double (l:=(15059710595609/50000000000000 : ℝ)) (u:=(30119421191221/100000000000000 : ℝ)) (y:=(-6/5 : ℝ)) b5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b7 := Box.double (l:=(9071795328939/100000000000000 : ℝ)) (u:=(4535897664471/50000000000000 : ℝ)) (y:=(-12/5 : ℝ)) b6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b8 := Box.double (l:=(822974704901/100000000000000 : ℝ)) (u:=(822974704903/100000000000000 : ℝ)) (y:=(-24/5 : ℝ)) b7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b9 := Box.double (l:=(6772873649/100000000000000 : ℝ)) (u:=(135457473/2000000000000 : ℝ)) (y:=(-48/5 : ℝ)) b8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b10 : Box (Real.exp (-(1/30 : ℝ) * (288 : ℝ))) (6772873649/100000000000000 : ℝ) (135457473/2000000000000 : ℝ) := by
    rw [show -(1/30 : ℝ) * (288 : ℝ) = (-48/5 : ℝ) by norm_num]
    exact b9
  have b11 := Box.mul (l:=(239636385597/100000000000000 : ℝ)) (u:=(119818192817/50000000000000 : ℝ)) (Box.exactVal (35381788885607/1000000000000 : ℝ)) b10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b12 := Box.add (l:=(47128076107783/12500000000000 : ℝ)) (u:=(75404921772463/20000000000000 : ℝ)) b3 b11 (by norm_num) (by norm_num)
  have b13 : Box (Real.exp (-12/25 : ℝ)) (30939169590307/50000000000000 : ℝ) (12375667836123/20000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-12/25 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b14 := Box.double (l:=(38289288597511/100000000000000 : ℝ)) (u:=(38289288597513/100000000000000 : ℝ)) (y:=(-24/25 : ℝ)) b13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b15 := Box.double (l:=(7330348106517/50000000000000 : ℝ)) (u:=(14660696213037/100000000000000 : ℝ)) (y:=(-48/25 : ℝ)) b14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b16 : Box (Real.exp (-(1/150 : ℝ) * (288 : ℝ))) (7330348106517/50000000000000 : ℝ) (14660696213037/100000000000000 : ℝ) := by
    rw [show -(1/150 : ℝ) * (288 : ℝ) = (-48/25 : ℝ) by norm_num]
    exact b15
  have b17 := Box.mul (l:=(174087201628807/100000000000000 : ℝ)) (u:=(174087201628843/100000000000000 : ℝ)) (Box.exactVal (59372078617261/5000000000000 : ℝ)) b16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b18 := Box.sub (l:=(202937407233421/100000000000000 : ℝ)) (u:=(50734351808377/25000000000000 : ℝ)) b12 b17 (by norm_num) (by norm_num)
  have b19 := Box.add (l:=(-16910625920929/100000000000000 : ℝ)) (u:=(-8455312960421/50000000000000 : ℝ)) b18 (Box.exactVal (-4396960663087/2000000000000 : ℝ)) (by norm_num) (by norm_num)
  exact ⟨le_trans (by norm_num) b19.1, le_trans b19.2 (by norm_num)⟩

private theorem sample11 : (-433/1000 : ℝ) ≤ (67026600765709/10000000000000 : ℝ) * Real.exp (-(1/500 : ℝ) * (338 : ℝ)) +
      (35381788885607/1000000000000 : ℝ) * Real.exp (-(1/30 : ℝ) * (338 : ℝ)) - (59372078617261/5000000000000 : ℝ) * Real.exp (-(1/150 : ℝ) * (338 : ℝ)) +
      (-4396960663087/2000000000000 : ℝ) ∧ (67026600765709/10000000000000 : ℝ) * Real.exp (-(1/500 : ℝ) * (338 : ℝ)) + (35381788885607/1000000000000 : ℝ) * Real.exp (-(1/30 : ℝ) * (338 : ℝ)) -
      (59372078617261/5000000000000 : ℝ) * Real.exp (-(1/150 : ℝ) * (338 : ℝ)) + (-4396960663087/2000000000000 : ℝ) ≤ (507/1000 : ℝ) := by
  have b0 : Box (Real.exp (-169/500 : ℝ)) (17829882197457/25000000000000 : ℝ) (71319528789829/100000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-169/500 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b1 := Box.double (l:=(50864751868031/100000000000000 : ℝ)) (u:=(50864751868033/100000000000000 : ℝ)) (y:=(-169/250 : ℝ)) b0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b2 : Box (Real.exp (-(1/500 : ℝ) * (338 : ℝ))) (50864751868031/100000000000000 : ℝ) (50864751868033/100000000000000 : ℝ) := by
    rw [show -(1/500 : ℝ) * (338 : ℝ) = (-169/250 : ℝ) by norm_num]
    exact b1
  have b3 := Box.mul (l:=(42616142706317/12500000000000 : ℝ)) (u:=(6818582833011/2000000000000 : ℝ)) (Box.exactVal (67026600765709/10000000000000 : ℝ)) b2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b4 : Box (Real.exp (-169/480 : ℝ)) (35161075887069/50000000000000 : ℝ) (70322151774139/100000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-169/480 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b5 := Box.double (l:=(49452050301449/100000000000000 : ℝ)) (u:=(49452050301451/100000000000000 : ℝ)) (y:=(-169/240 : ℝ)) b4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b6 := Box.double (l:=(2445505279017/10000000000000 : ℝ)) (u:=(24455052790173/100000000000000 : ℝ)) (y:=(-169/120 : ℝ)) b5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b7 := Box.double (l:=(59804960697/1000000000000 : ℝ)) (u:=(2990248034851/50000000000000 : ℝ)) (y:=(-169/60 : ℝ)) b6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b8 := Box.double (l:=(89415833099/25000000000000 : ℝ)) (u:=(178831666199/50000000000000 : ℝ)) (y:=(-169/30 : ℝ)) b7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b9 := Box.double (l:=(1279230593/100000000000000 : ℝ)) (u:=(639615297/50000000000000 : ℝ)) (y:=(-169/15 : ℝ)) b8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b10 : Box (Real.exp (-(1/30 : ℝ) * (338 : ℝ))) (1279230593/100000000000000 : ℝ) (639615297/50000000000000 : ℝ) := by
    rw [show -(1/30 : ℝ) * (338 : ℝ) = (-169/15 : ℝ) by norm_num]
    exact b9
  have b11 := Box.mul (l:=(45261466777/100000000000000 : ℝ)) (u:=(45261466813/100000000000000 : ℝ)) (Box.exactVal (35381788885607/1000000000000 : ℝ)) b10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b12 := Box.add (l:=(340974403117313/100000000000000 : ℝ)) (u:=(340974403117363/100000000000000 : ℝ)) b3 b11 (by norm_num) (by norm_num)
  have b13 : Box (Real.exp (-169/600 : ℝ)) (37726257550167/50000000000000 : ℝ) (15090503020067/20000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-169/600 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b14 := Box.double (l:=(56930820349661/100000000000000 : ℝ)) (u:=(56930820349663/100000000000000 : ℝ)) (y:=(-169/300 : ℝ)) b13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b15 := Box.double (l:=(32411183056853/100000000000000 : ℝ)) (u:=(32411183056857/100000000000000 : ℝ)) (y:=(-169/150 : ℝ)) b14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b16 := Box.double (l:=(1313105983931/12500000000000 : ℝ)) (u:=(10504847871451/100000000000000 : ℝ)) (y:=(-169/75 : ℝ)) b15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b17 : Box (Real.exp (-(1/150 : ℝ) * (338 : ℝ))) (1313105983931/12500000000000 : ℝ) (10504847871451/100000000000000 : ℝ) := by
    rw [show -(1/150 : ℝ) * (338 : ℝ) = (-169/75 : ℝ) by norm_num]
    exact b16
  have b18 := Box.mul (l:=(24947786147439/20000000000000 : ℝ)) (u:=(7796183171077/6250000000000 : ℝ)) (Box.exactVal (59372078617261/5000000000000 : ℝ)) b17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b19 := Box.sub (l:=(216235472380081/100000000000000 : ℝ)) (u:=(27029434047521/12500000000000 : ℝ)) b12 b18 (by norm_num) (by norm_num)
  have b20 := Box.add (l:=(-3612560774269/100000000000000 : ℝ)) (u:=(-1806280387091/50000000000000 : ℝ)) b19 (Box.exactVal (-4396960663087/2000000000000 : ℝ)) (by norm_num) (by norm_num)
  exact ⟨le_trans (by norm_num) b20.1, le_trans b20.2 (by norm_num)⟩

private theorem sample12 : (-411/1000 : ℝ) ≤ (67026600765709/10000000000000 : ℝ) * Real.exp (-(1/500 : ℝ) * (388 : ℝ)) +
      (35381788885607/1000000000000 : ℝ) * Real.exp (-(1/30 : ℝ) * (388 : ℝ)) - (59372078617261/5000000000000 : ℝ) * Real.exp (-(1/150 : ℝ) * (388 : ℝ)) +
      (-4396960663087/2000000000000 : ℝ) ∧ (67026600765709/10000000000000 : ℝ) * Real.exp (-(1/500 : ℝ) * (388 : ℝ)) + (35381788885607/1000000000000 : ℝ) * Real.exp (-(1/30 : ℝ) * (388 : ℝ)) -
      (59372078617261/5000000000000 : ℝ) * Real.exp (-(1/150 : ℝ) * (388 : ℝ)) + (-4396960663087/2000000000000 : ℝ) ≤ (429/1000 : ℝ) := by
  have b0 : Box (Real.exp (-97/250 : ℝ)) (6784123432641/10000000000000 : ℝ) (67841234326411/100000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-97/250 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b1 := Box.double (l:=(11506082687327/25000000000000 : ℝ)) (u:=(46024330749311/100000000000000 : ℝ)) (y:=(-97/125 : ℝ)) b0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b2 : Box (Real.exp (-(1/500 : ℝ) * (388 : ℝ))) (11506082687327/25000000000000 : ℝ) (46024330749311/100000000000000 : ℝ) := by
    rw [show -(1/500 : ℝ) * (388 : ℝ) = (-97/125 : ℝ) by norm_num]
    exact b1
  have b3 := Box.mul (l:=(308485444264281/100000000000000 : ℝ)) (u:=(154242722132151/50000000000000 : ℝ)) (Box.exactVal (67026600765709/10000000000000 : ℝ)) b2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b4 : Box (Real.exp (-97/240 : ℝ)) (66753285652103/100000000000000 : ℝ) (8344160706513/12500000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-97/240 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b5 := Box.double (l:=(5570001431689/12500000000000 : ℝ)) (u:=(22280005726757/50000000000000 : ℝ)) (y:=(-97/120 : ℝ)) b4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b6 := Box.double (l:=(19855946207371/100000000000000 : ℝ)) (u:=(19855946207373/100000000000000 : ℝ)) (y:=(-97/60 : ℝ)) b5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b7 := Box.double (l:=(39425859979/1000000000000 : ℝ)) (u:=(3942585997901/100000000000000 : ℝ)) (y:=(-97/30 : ℝ)) b6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b8 := Box.double (l:=(38859960877/25000000000000 : ℝ)) (u:=(155439843509/100000000000000 : ℝ)) (y:=(-97/15 : ℝ)) b7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b9 := Box.double (l:=(241615449/100000000000000 : ℝ)) (u:=(4832309/2000000000000 : ℝ)) (y:=(-194/15 : ℝ)) b8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b10 : Box (Real.exp (-(1/30 : ℝ) * (388 : ℝ))) (241615449/100000000000000 : ℝ) (4832309/2000000000000 : ℝ) := by
    rw [show -(1/30 : ℝ) * (388 : ℝ) = (-194/15 : ℝ) by norm_num]
    exact b9
  have b11 := Box.mul (l:=(1068598351/12500000000000 : ℝ)) (u:=(2137196711/25000000000000 : ℝ)) (Box.exactVal (35381788885607/1000000000000 : ℝ)) b10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b12 := Box.add (l:=(308493993051089/100000000000000 : ℝ)) (u:=(154246996525573/50000000000000 : ℝ)) b3 b11 (by norm_num) (by norm_num)
  have b13 : Box (Real.exp (-97/300 : ℝ)) (72373256996609/100000000000000 : ℝ) (7237325699661/10000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-97/300 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b14 := Box.double (l:=(13094720820743/25000000000000 : ℝ)) (u:=(26189441641487/50000000000000 : ℝ)) (y:=(-97/150 : ℝ)) b13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b15 := Box.double (l:=(428679283433/1562500000000 : ℝ)) (u:=(5487094827943/20000000000000 : ℝ)) (y:=(-97/75 : ℝ)) b14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b16 := Box.double (l:=(1881763103177/25000000000000 : ℝ)) (u:=(752705241271/10000000000000 : ℝ)) (y:=(-194/75 : ℝ)) b15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b17 : Box (Real.exp (-(1/150 : ℝ) * (388 : ℝ))) (1881763103177/25000000000000 : ℝ) (752705241271/10000000000000 : ℝ) := by
    rw [show -(1/150 : ℝ) * (388 : ℝ) = (-194/75 : ℝ) by norm_num]
    exact b16
  have b18 := Box.mul (l:=(22344837380177/25000000000000 : ℝ)) (u:=(89379349520733/100000000000000 : ℝ)) (Box.exactVal (59372078617261/5000000000000 : ℝ)) b17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b19 := Box.sub (l:=(54778660882589/25000000000000 : ℝ)) (u:=(109557321765219/50000000000000 : ℝ)) b12 b18 (by norm_num) (by norm_num)
  have b20 := Box.add (l:=(-366694811997/50000000000000 : ℝ)) (u:=(-91673702989/12500000000000 : ℝ)) b19 (Box.exactVal (-4396960663087/2000000000000 : ℝ)) (by norm_num) (by norm_num)
  exact ⟨le_trans (by norm_num) b20.1, le_trans b20.2 (by norm_num)⟩

private theorem sample13 : (-69/200 : ℝ) ≤ (67026600765709/10000000000000 : ℝ) * Real.exp (-(1/500 : ℝ) * (438 : ℝ)) +
      (35381788885607/1000000000000 : ℝ) * Real.exp (-(1/30 : ℝ) * (438 : ℝ)) - (59372078617261/5000000000000 : ℝ) * Real.exp (-(1/150 : ℝ) * (438 : ℝ)) +
      (-4396960663087/2000000000000 : ℝ) ∧ (67026600765709/10000000000000 : ℝ) * Real.exp (-(1/500 : ℝ) * (438 : ℝ)) + (35381788885607/1000000000000 : ℝ) * Real.exp (-(1/30 : ℝ) * (438 : ℝ)) -
      (59372078617261/5000000000000 : ℝ) * Real.exp (-(1/150 : ℝ) * (438 : ℝ)) + (-4396960663087/2000000000000 : ℝ) ≤ (87/200 : ℝ) := by
  have b0 : Box (Real.exp (-219/500 : ℝ)) (64532578285729/100000000000000 : ℝ) (6453257828573/10000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-219/500 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b1 := Box.double (l:=(41644536602037/100000000000000 : ℝ)) (u:=(41644536602039/100000000000000 : ℝ)) (y:=(-219/250 : ℝ)) b0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b2 : Box (Real.exp (-(1/500 : ℝ) * (438 : ℝ))) (41644536602037/100000000000000 : ℝ) (41644536602039/100000000000000 : ℝ) := by
    rw [show -(1/500 : ℝ) * (438 : ℝ) = (-219/250 : ℝ) by norm_num]
    exact b1
  have b3 := Box.mul (l:=(34891146611221/12500000000000 : ℝ)) (u:=(279129172889783/100000000000000 : ℝ)) (Box.exactVal (67026600765709/10000000000000 : ℝ)) b2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b4 : Box (Real.exp (-73/160 : ℝ)) (6336554034443/10000000000000 : ℝ) (63365540344431/100000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-73/160 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b5 := Box.double (l:=(8030383406283/20000000000000 : ℝ)) (u:=(20075958515709/50000000000000 : ℝ)) (y:=(-73/80 : ℝ)) b4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b6 := Box.double (l:=(1007610275811/6250000000000 : ℝ)) (u:=(16121764412979/100000000000000 : ℝ)) (y:=(-73/40 : ℝ)) b5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b7 := Box.double (l:=(1299556438937/50000000000000 : ℝ)) (u:=(649778219469/25000000000000 : ℝ)) (y:=(-73/20 : ℝ)) b6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b8 := Box.double (l:=(67553877519/100000000000000 : ℝ)) (u:=(844423469/1250000000000 : ℝ)) (y:=(-73/10 : ℝ)) b7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b9 := Box.double (l:=(45635263/100000000000000 : ℝ)) (u:=(713051/1562500000000 : ℝ)) (y:=(-73/5 : ℝ)) b8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b10 : Box (Real.exp (-(1/30 : ℝ) * (438 : ℝ))) (45635263/100000000000000 : ℝ) (713051/1562500000000 : ℝ) := by
    rw [show -(1/30 : ℝ) * (438 : ℝ) = (-73/5 : ℝ) by norm_num]
    exact b9
  have b11 := Box.mul (l:=(1614657241/100000000000000 : ℝ)) (u:=(1614657277/100000000000000 : ℝ)) (Box.exactVal (35381788885607/1000000000000 : ℝ)) b10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b12 := Box.add (l:=(279130787547009/100000000000000 : ℝ)) (u:=(13956539377353/5000000000000 : ℝ)) b3 b11 (by norm_num) (by norm_num)
  have b13 : Box (Real.exp (-73/200 : ℝ)) (69419665087797/100000000000000 : ℝ) (34709832543899/50000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-73/200 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b14 := Box.double (l:=(48190899009019/100000000000000 : ℝ)) (u:=(48190899009021/100000000000000 : ℝ)) (y:=(-73/100 : ℝ)) b13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b15 := Box.double (l:=(11611813736487/50000000000000 : ℝ)) (u:=(23223627472977/100000000000000 : ℝ)) (y:=(-73/50 : ℝ)) b14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b16 := Box.double (l:=(2696684365017/50000000000000 : ℝ)) (u:=(5393368730037/100000000000000 : ℝ)) (y:=(-73/25 : ℝ)) b15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b17 : Box (Real.exp (-(1/150 : ℝ) * (438 : ℝ))) (2696684365017/50000000000000 : ℝ) (5393368730037/100000000000000 : ℝ) := by
    rw [show -(1/150 : ℝ) * (438 : ℝ) = (-73/25 : ℝ) by norm_num]
    exact b16
  have b18 := Box.mul (l:=(64043102450291/100000000000000 : ℝ)) (u:=(64043102450327/100000000000000 : ℝ)) (Box.exactVal (59372078617261/5000000000000 : ℝ)) b17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b19 := Box.sub (l:=(107543842548341/50000000000000 : ℝ)) (u:=(215087685096769/100000000000000 : ℝ)) b12 b18 (by norm_num) (by norm_num)
  have b20 := Box.add (l:=(-1190087014417/25000000000000 : ℝ)) (u:=(-4760348057581/100000000000000 : ℝ)) b19 (Box.exactVal (-4396960663087/2000000000000 : ℝ)) (by norm_num) (by norm_num)
  exact ⟨le_trans (by norm_num) b20.1, le_trans b20.2 (by norm_num)⟩

private theorem sample14 : (-63/200 : ℝ) ≤ (67026600765709/10000000000000 : ℝ) * Real.exp (-(1/500 : ℝ) * (488 : ℝ)) +
      (35381788885607/1000000000000 : ℝ) * Real.exp (-(1/30 : ℝ) * (488 : ℝ)) - (59372078617261/5000000000000 : ℝ) * Real.exp (-(1/150 : ℝ) * (488 : ℝ)) +
      (-4396960663087/2000000000000 : ℝ) ∧ (67026600765709/10000000000000 : ℝ) * Real.exp (-(1/500 : ℝ) * (488 : ℝ)) + (35381788885607/1000000000000 : ℝ) * Real.exp (-(1/30 : ℝ) * (488 : ℝ)) -
      (59372078617261/5000000000000 : ℝ) * Real.exp (-(1/150 : ℝ) * (488 : ℝ)) + (-4396960663087/2000000000000 : ℝ) ≤ (89/200 : ℝ) := by
  have b0 : Box (Real.exp (-61/125 : ℝ)) (61385287304281/100000000000000 : ℝ) (30692643652141/50000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-61/125 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b1 := Box.double (l:=(37681534974291/100000000000000 : ℝ)) (u:=(37681534974293/100000000000000 : ℝ)) (y:=(-122/125 : ℝ)) b0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b2 : Box (Real.exp (-(1/500 : ℝ) * (488 : ℝ))) (37681534974291/100000000000000 : ℝ) (37681534974293/100000000000000 : ℝ) := by
    rw [show -(1/500 : ℝ) * (488 : ℝ) = (-122/125 : ℝ) by norm_num]
    exact b1
  have b3 := Box.mul (l:=(25256652009609/10000000000000 : ℝ)) (u:=(31570815012013/12500000000000 : ℝ)) (Box.exactVal (67026600765709/10000000000000 : ℝ)) b2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b4 : Box (Real.exp (-61/240 : ℝ)) (19389063271309/25000000000000 : ℝ) (77556253085237/100000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-61/240 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b5 := Box.double (l:=(60149723926211/100000000000000 : ℝ)) (u:=(30074861963107/50000000000000 : ℝ)) (y:=(-61/120 : ℝ)) b4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b6 := Box.double (l:=(18089946441997/50000000000000 : ℝ)) (u:=(18089946441999/50000000000000 : ℝ)) (y:=(-61/60 : ℝ)) b5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b7 := Box.double (l:=(3272461622743/25000000000000 : ℝ)) (u:=(409057702843/3125000000000 : ℝ)) (y:=(-61/30 : ℝ)) b6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b8 := Box.double (l:=(428360202893/25000000000000 : ℝ)) (u:=(856720405787/50000000000000 : ℝ)) (y:=(-61/15 : ℝ)) b7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b9 := Box.double (l:=(29358794147/100000000000000 : ℝ)) (u:=(7339698537/25000000000000 : ℝ)) (y:=(-122/15 : ℝ)) b8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b10 := Box.double (l:=(8619387/100000000000000 : ℝ)) (u:=(2154847/25000000000000 : ℝ)) (y:=(-244/15 : ℝ)) b9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b11 : Box (Real.exp (-(1/30 : ℝ) * (488 : ℝ))) (8619387/100000000000000 : ℝ) (2154847/25000000000000 : ℝ) := by
    rw [show -(1/30 : ℝ) * (488 : ℝ) = (-244/15 : ℝ) by norm_num]
    exact b10
  have b12 := Box.mul (l:=(304969331/100000000000000 : ℝ)) (u:=(304969367/100000000000000 : ℝ)) (Box.exactVal (35381788885607/1000000000000 : ℝ)) b11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b13 := Box.add (l:=(252566825065421/100000000000000 : ℝ)) (u:=(252566825065471/100000000000000 : ℝ)) b3 b12 (by norm_num) (by norm_num)
  have b14 : Box (Real.exp (-61/150 : ℝ)) (66586610868263/100000000000000 : ℝ) (8323326358533/12500000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-61/150 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b15 := Box.double (l:=(22168883734607/50000000000000 : ℝ)) (u:=(44337767469217/100000000000000 : ℝ)) (y:=(-61/75 : ℝ)) b14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b16 := Box.double (l:=(982918812077/5000000000000 : ℝ)) (u:=(2457297030193/12500000000000 : ℝ)) (y:=(-122/75 : ℝ)) b15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b17 := Box.double (l:=(3864517564539/100000000000000 : ℝ)) (u:=(1932258782271/50000000000000 : ℝ)) (y:=(-244/75 : ℝ)) b16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b18 : Box (Real.exp (-(1/150 : ℝ) * (488 : ℝ))) (3864517564539/100000000000000 : ℝ) (1932258782271/50000000000000 : ℝ) := by
    rw [show -(1/150 : ℝ) * (488 : ℝ) = (-244/75 : ℝ) by norm_num]
    exact b17
  have b19 := Box.mul (l:=(45888888131919/100000000000000 : ℝ)) (u:=(9177777626391/20000000000000 : ℝ)) (Box.exactVal (59372078617261/5000000000000 : ℝ)) b18 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b20 := Box.sub (l:=(103338968466733/50000000000000 : ℝ)) (u:=(12917371058347/6250000000000 : ℝ)) b13 b19 (by norm_num) (by norm_num)
  have b21 := Box.add (l:=(-3292524055221/25000000000000 : ℝ)) (u:=(-6585048110399/50000000000000 : ℝ)) b20 (Box.exactVal (-4396960663087/2000000000000 : ℝ)) (by norm_num) (by norm_num)
  exact ⟨le_trans (by norm_num) b21.1, le_trans b21.2 (by norm_num)⟩

private theorem sample15 : (-32/125 : ℝ) ≤ (67026600765709/10000000000000 : ℝ) * Real.exp (-(1/500 : ℝ) * (538 : ℝ)) +
      (35381788885607/1000000000000 : ℝ) * Real.exp (-(1/30 : ℝ) * (538 : ℝ)) - (59372078617261/5000000000000 : ℝ) * Real.exp (-(1/150 : ℝ) * (538 : ℝ)) +
      (-4396960663087/2000000000000 : ℝ) ∧ (67026600765709/10000000000000 : ℝ) * Real.exp (-(1/500 : ℝ) * (538 : ℝ)) + (35381788885607/1000000000000 : ℝ) * Real.exp (-(1/30 : ℝ) * (538 : ℝ)) -
      (59372078617261/5000000000000 : ℝ) * Real.exp (-(1/150 : ℝ) * (538 : ℝ)) + (-4396960663087/2000000000000 : ℝ) ≤ (58/125 : ℝ) := by
  have b0 : Box (Real.exp (-269/1000 : ℝ)) (76414325564819/100000000000000 : ℝ) (3820716278241/5000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-269/1000 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b1 := Box.double (l:=(58391491515261/100000000000000 : ℝ)) (u:=(456183527463/781250000000 : ℝ)) (y:=(-269/500 : ℝ)) b0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b2 := Box.double (l:=(34095662813767/100000000000000 : ℝ)) (u:=(8523915703443/25000000000000 : ℝ)) (y:=(-269/250 : ℝ)) b1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b3 : Box (Real.exp (-(1/500 : ℝ) * (538 : ℝ))) (34095662813767/100000000000000 : ℝ) (8523915703443/25000000000000 : ℝ) := by
    rw [show -(1/500 : ℝ) * (538 : ℝ) = (-269/250 : ℝ) by norm_num]
    exact b2
  have b4 := Box.mul (l:=(228531637926059/100000000000000 : ℝ)) (u:=(228531637926093/100000000000000 : ℝ)) (Box.exactVal (67026600765709/10000000000000 : ℝ)) b3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b5 : Box (Real.exp (-269/960 : ℝ)) (75562630291/100000000000 : ℝ) (75562630291001/100000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-269/960 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b6 := Box.double (l:=(57097110964943/100000000000000 : ℝ)) (u:=(28548555482473/50000000000000 : ℝ)) (y:=(-269/480 : ℝ)) b5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b7 := Box.double (l:=(3260080080543/10000000000000 : ℝ)) (u:=(16300400402717/50000000000000 : ℝ)) (y:=(-269/240 : ℝ)) b6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b8 := Box.double (l:=(10628122131553/100000000000000 : ℝ)) (u:=(2657030532889/25000000000000 : ℝ)) (y:=(-269/120 : ℝ)) b7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b9 := Box.double (l:=(70598112527/6250000000000 : ℝ)) (u:=(1129569800433/100000000000000 : ℝ)) (y:=(-269/60 : ℝ)) b8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b10 := Box.double (l:=(637963967/5000000000000 : ℝ)) (u:=(12759279341/100000000000000 : ℝ)) (y:=(-269/30 : ℝ)) b9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b11 := Box.double (l:=(203499/12500000000000 : ℝ)) (u:=(1627993/100000000000000 : ℝ)) (y:=(-269/15 : ℝ)) b10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b12 : Box (Real.exp (-(1/30 : ℝ) * (538 : ℝ))) (203499/12500000000000 : ℝ) (1627993/100000000000000 : ℝ) := by
    rw [show -(1/30 : ℝ) * (538 : ℝ) = (-269/15 : ℝ) by norm_num]
    exact b11
  have b13 := Box.mul (l:=(57601269/100000000000000 : ℝ)) (u:=(11520261/20000000000000 : ℝ)) (Box.exactVal (35381788885607/1000000000000 : ℝ)) b12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b14 := Box.add (l:=(7141615485229/3125000000000 : ℝ)) (u:=(114265847763699/50000000000000 : ℝ)) b4 b13 (by norm_num) (by norm_num)
  have b15 : Box (Real.exp (-269/600 : ℝ)) (31934587564733/50000000000000 : ℝ) (63869175129467/100000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-269/600 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b16 := Box.double (l:=(40792715317183/100000000000000 : ℝ)) (u:=(20396357658593/50000000000000 : ℝ)) (y:=(-269/300 : ℝ)) b15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b17 := Box.double (l:=(16640456229487/100000000000000 : ℝ)) (u:=(1664045622949/10000000000000 : ℝ)) (y:=(-269/150 : ℝ)) b16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b18 := Box.double (l:=(1384523917627/50000000000000 : ℝ)) (u:=(346130979407/12500000000000 : ℝ)) (y:=(-269/75 : ℝ)) b17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b19 : Box (Real.exp (-(1/150 : ℝ) * (538 : ℝ))) (1384523917627/50000000000000 : ℝ) (346130979407/12500000000000 : ℝ) := by
    rw [show -(1/150 : ℝ) * (538 : ℝ) = (-269/75 : ℝ) by norm_num]
    exact b18
  have b20 := Box.mul (l:=(32880825153931/100000000000000 : ℝ)) (u:=(8220206288489/25000000000000 : ℝ)) (Box.exactVal (59372078617261/5000000000000 : ℝ)) b19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b21 := Box.sub (l:=(48912717593343/25000000000000 : ℝ)) (u:=(195650870373467/100000000000000 : ℝ)) b14 b20 (by norm_num) (by norm_num)
  have b22 := Box.add (l:=(-12098581390489/50000000000000 : ℝ)) (u:=(-24197162780883/100000000000000 : ℝ)) b21 (Box.exactVal (-4396960663087/2000000000000 : ℝ)) (by norm_num) (by norm_num)
  exact ⟨le_trans (by norm_num) b22.1, le_trans b22.2 (by norm_num)⟩

private theorem sample16 : (-89/250 : ℝ) ≤ (67026600765709/10000000000000 : ℝ) * Real.exp (-(1/500 : ℝ) * (584 : ℝ)) +
      (35381788885607/1000000000000 : ℝ) * Real.exp (-(1/30 : ℝ) * (584 : ℝ)) - (59372078617261/5000000000000 : ℝ) * Real.exp (-(1/150 : ℝ) * (584 : ℝ)) +
      (-4396960663087/2000000000000 : ℝ) ∧ (67026600765709/10000000000000 : ℝ) * Real.exp (-(1/500 : ℝ) * (584 : ℝ)) + (35381788885607/1000000000000 : ℝ) * Real.exp (-(1/30 : ℝ) * (584 : ℝ)) -
      (59372078617261/5000000000000 : ℝ) * Real.exp (-(1/150 : ℝ) * (584 : ℝ)) + (-4396960663087/2000000000000 : ℝ) ≤ (43/125 : ℝ) := by
  have b0 : Box (Real.exp (-73/250 : ℝ)) (14935370719467/20000000000000 : ℝ) (9334606699667/12500000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-73/250 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b1 := Box.double (l:=(27883162315989/50000000000000 : ℝ)) (u:=(2788316231599/5000000000000 : ℝ)) (y:=(-73/125 : ℝ)) b0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b2 := Box.double (l:=(31098829629591/100000000000000 : ℝ)) (u:=(15549414814797/50000000000000 : ℝ)) (y:=(-146/125 : ℝ)) b1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b3 : Box (Real.exp (-(1/500 : ℝ) * (584 : ℝ))) (31098829629591/100000000000000 : ℝ) (15549414814797/50000000000000 : ℝ) := by
    rw [show -(1/500 : ℝ) * (584 : ℝ) = (-146/125 : ℝ) by norm_num]
    exact b2
  have b4 := Box.mul (l:=(208444883786339/100000000000000 : ℝ)) (u:=(5211122094659/2500000000000 : ℝ)) (Box.exactVal (67026600765709/10000000000000 : ℝ)) b3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b5 : Box (Real.exp (-73/240 : ℝ)) (73773789988701/100000000000000 : ℝ) (36886894994351/50000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-73/240 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b6 := Box.double (l:=(54425720892969/100000000000000 : ℝ)) (u:=(13606430223243/25000000000000 : ℝ)) (y:=(-73/120 : ℝ)) b5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b7 := Box.double (l:=(29621590947193/100000000000000 : ℝ)) (u:=(29621590947197/100000000000000 : ℝ)) (y:=(-73/60 : ℝ)) b6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b8 := Box.double (l:=(2193596625607/25000000000000 : ℝ)) (u:=(8774386502431/100000000000000 : ℝ)) (y:=(-73/30 : ℝ)) b7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b9 := Box.double (l:=(769898584939/100000000000000 : ℝ)) (u:=(769898584941/100000000000000 : ℝ)) (y:=(-73/15 : ℝ)) b8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b10 := Box.double (l:=(592743831/10000000000000 : ℝ)) (u:=(5927438311/100000000000000 : ℝ)) (y:=(-146/15 : ℝ)) b9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b11 := Box.double (l:=(70269/20000000000000 : ℝ)) (u:=(175673/50000000000000 : ℝ)) (y:=(-292/15 : ℝ)) b10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b12 : Box (Real.exp (-(1/30 : ℝ) * (584 : ℝ))) (70269/20000000000000 : ℝ) (175673/50000000000000 : ℝ) := by
    rw [show -(1/30 : ℝ) * (584 : ℝ) = (-292/15 : ℝ) by norm_num]
    exact b11
  have b13 := Box.mul (l:=(6215607/50000000000000 : ℝ)) (u:=(1989/16000000000 : ℝ)) (Box.exactVal (35381788885607/1000000000000 : ℝ)) b12 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b14 := Box.add (l:=(208444896217553/100000000000000 : ℝ)) (u:=(20844489621761/10000000000000 : ℝ)) b4 b13 (by norm_num) (by norm_num)
  have b15 : Box (Real.exp (-73/150 : ℝ)) (61467188942979/100000000000000 : ℝ) (3073359447149/5000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-73/150 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b16 := Box.double (l:=(18891076582759/50000000000000 : ℝ)) (u:=(37782153165521/100000000000000 : ℝ)) (y:=(-73/75 : ℝ)) b15 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b17 := Box.double (l:=(7137455489113/50000000000000 : ℝ)) (u:=(14274910978229/100000000000000 : ℝ)) (y:=(-146/75 : ℝ)) b16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b18 := Box.double (l:=(1018865417181/50000000000000 : ℝ)) (u:=(509432708591/25000000000000 : ℝ)) (y:=(-292/75 : ℝ)) b17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b19 : Box (Real.exp (-(1/150 : ℝ) * (584 : ℝ))) (1018865417181/50000000000000 : ℝ) (509432708591/25000000000000 : ℝ) := by
    rw [show -(1/150 : ℝ) * (584 : ℝ) = (-292/75 : ℝ) by norm_num]
    exact b18
  have b20 := Box.mul (l:=(24196863059711/100000000000000 : ℝ)) (u:=(3024607882467/12500000000000 : ℝ)) (Box.exactVal (59372078617261/5000000000000 : ℝ)) b19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b21 := Box.sub (l:=(184248033157817/100000000000000 : ℝ)) (u:=(184248033157899/100000000000000 : ℝ)) b14 b20 (by norm_num) (by norm_num)
  have b22 := Box.add (l:=(-35599999996533/100000000000000 : ℝ)) (u:=(-35599999996451/100000000000000 : ℝ)) b21 (Box.exactVal (-4396960663087/2000000000000 : ℝ)) (by norm_num) (by norm_num)
  exact ⟨le_trans (by norm_num) b22.1, le_trans b22.2 (by norm_num)⟩

def claim1 : Prop :=
  ∃ a b v o : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ v ∧ v ≤ (593721/50000 : ℝ) ∧
  (1/500 : ℝ) ≤ (1/500 : ℝ) ∧ (1/500 : ℝ) ≤ (1/300 : ℝ) ∧
  (1/75 : ℝ) ≤ (1/30 : ℝ) ∧ (1/30 : ℝ) ≤ (1/30 : ℝ) ∧
  (40 : ℝ) ≤ a * Layered.dropAt (584 : ℝ) (1/500 : ℝ) +
    b * Layered.dropAt (584 : ℝ) (1/30 : ℝ) ∧
  ((-56/5 : ℝ) ≤ a * Real.exp (-(1/500 : ℝ) * (0 : ℝ)) +
      b * Real.exp (-(1/30 : ℝ) * (0 : ℝ)) - v * Real.exp (-(1/150 : ℝ) * (0 : ℝ)) +
      o ∧ a * Real.exp (-(1/500 : ℝ) * (0 : ℝ)) + b * Real.exp (-(1/30 : ℝ) * (0 : ℝ)) -
      v * Real.exp (-(1/150 : ℝ) * (0 : ℝ)) + o ≤ (156/5 : ℝ)) ∧
  ((-67/5 : ℝ) ≤ a * Real.exp (-(1/500 : ℝ) * (4 : ℝ)) +
      b * Real.exp (-(1/30 : ℝ) * (4 : ℝ)) - v * Real.exp (-(1/150 : ℝ) * (4 : ℝ)) +
      o ∧ a * Real.exp (-(1/500 : ℝ) * (4 : ℝ)) + b * Real.exp (-(1/30 : ℝ) * (4 : ℝ)) -
      v * Real.exp (-(1/150 : ℝ) * (4 : ℝ)) + o ≤ (123/5 : ℝ)) ∧
  ((-349/25 : ℝ) ≤ a * Real.exp (-(1/500 : ℝ) * (8 : ℝ)) +
      b * Real.exp (-(1/30 : ℝ) * (8 : ℝ)) - v * Real.exp (-(1/150 : ℝ) * (8 : ℝ)) +
      o ∧ a * Real.exp (-(1/500 : ℝ) * (8 : ℝ)) + b * Real.exp (-(1/30 : ℝ) * (8 : ℝ)) -
      v * Real.exp (-(1/150 : ℝ) * (8 : ℝ)) + o ≤ (506/25 : ℝ)) ∧
  ((-1269/100 : ℝ) ≤ a * Real.exp (-(1/500 : ℝ) * (18 : ℝ)) +
      b * Real.exp (-(1/30 : ℝ) * (18 : ℝ)) - v * Real.exp (-(1/150 : ℝ) * (18 : ℝ)) +
      o ∧ a * Real.exp (-(1/500 : ℝ) * (18 : ℝ)) + b * Real.exp (-(1/30 : ℝ) * (18 : ℝ)) -
      v * Real.exp (-(1/150 : ℝ) * (18 : ℝ)) + o ≤ (1391/100 : ℝ)) ∧
  ((-1121/100 : ℝ) ≤ a * Real.exp (-(1/500 : ℝ) * (28 : ℝ)) +
      b * Real.exp (-(1/30 : ℝ) * (28 : ℝ)) - v * Real.exp (-(1/150 : ℝ) * (28 : ℝ)) +
      o ∧ a * Real.exp (-(1/500 : ℝ) * (28 : ℝ)) + b * Real.exp (-(1/30 : ℝ) * (28 : ℝ)) -
      v * Real.exp (-(1/150 : ℝ) * (28 : ℝ)) + o ≤ (979/100 : ℝ)) ∧
  ((-229/25 : ℝ) ≤ a * Real.exp (-(1/500 : ℝ) * (38 : ℝ)) +
      b * Real.exp (-(1/30 : ℝ) * (38 : ℝ)) - v * Real.exp (-(1/150 : ℝ) * (38 : ℝ)) +
      o ∧ a * Real.exp (-(1/500 : ℝ) * (38 : ℝ)) + b * Real.exp (-(1/30 : ℝ) * (38 : ℝ)) -
      v * Real.exp (-(1/150 : ℝ) * (38 : ℝ)) + o ≤ (191/25 : ℝ)) ∧
  ((-77/20 : ℝ) ≤ a * Real.exp (-(1/500 : ℝ) * (88 : ℝ)) +
      b * Real.exp (-(1/30 : ℝ) * (88 : ℝ)) - v * Real.exp (-(1/150 : ℝ) * (88 : ℝ)) +
      o ∧ a * Real.exp (-(1/500 : ℝ) * (88 : ℝ)) + b * Real.exp (-(1/30 : ℝ) * (88 : ℝ)) -
      v * Real.exp (-(1/150 : ℝ) * (88 : ℝ)) + o ≤ (11/4 : ℝ)) ∧
  ((-42/25 : ℝ) ≤ a * Real.exp (-(1/500 : ℝ) * (138 : ℝ)) +
      b * Real.exp (-(1/30 : ℝ) * (138 : ℝ)) - v * Real.exp (-(1/150 : ℝ) * (138 : ℝ)) +
      o ∧ a * Real.exp (-(1/500 : ℝ) * (138 : ℝ)) + b * Real.exp (-(1/30 : ℝ) * (138 : ℝ)) -
      v * Real.exp (-(1/150 : ℝ) * (138 : ℝ)) + o ≤ (79/50 : ℝ)) ∧
  ((-23/25 : ℝ) ≤ a * Real.exp (-(1/500 : ℝ) * (188 : ℝ)) +
      b * Real.exp (-(1/30 : ℝ) * (188 : ℝ)) - v * Real.exp (-(1/150 : ℝ) * (188 : ℝ)) +
      o ∧ a * Real.exp (-(1/500 : ℝ) * (188 : ℝ)) + b * Real.exp (-(1/30 : ℝ) * (188 : ℝ)) -
      v * Real.exp (-(1/150 : ℝ) * (188 : ℝ)) + o ≤ (26/25 : ℝ)) ∧
  ((-147/250 : ℝ) ≤ a * Real.exp (-(1/500 : ℝ) * (238 : ℝ)) +
      b * Real.exp (-(1/30 : ℝ) * (238 : ℝ)) - v * Real.exp (-(1/150 : ℝ) * (238 : ℝ)) +
      o ∧ a * Real.exp (-(1/500 : ℝ) * (238 : ℝ)) + b * Real.exp (-(1/30 : ℝ) * (238 : ℝ)) -
      v * Real.exp (-(1/150 : ℝ) * (238 : ℝ)) + o ≤ (99/125 : ℝ)) ∧
  ((-419/1000 : ℝ) ≤ a * Real.exp (-(1/500 : ℝ) * (288 : ℝ)) +
      b * Real.exp (-(1/30 : ℝ) * (288 : ℝ)) - v * Real.exp (-(1/150 : ℝ) * (288 : ℝ)) +
      o ∧ a * Real.exp (-(1/500 : ℝ) * (288 : ℝ)) + b * Real.exp (-(1/30 : ℝ) * (288 : ℝ)) -
      v * Real.exp (-(1/150 : ℝ) * (288 : ℝ)) + o ≤ (661/1000 : ℝ)) ∧
  ((-433/1000 : ℝ) ≤ a * Real.exp (-(1/500 : ℝ) * (338 : ℝ)) +
      b * Real.exp (-(1/30 : ℝ) * (338 : ℝ)) - v * Real.exp (-(1/150 : ℝ) * (338 : ℝ)) +
      o ∧ a * Real.exp (-(1/500 : ℝ) * (338 : ℝ)) + b * Real.exp (-(1/30 : ℝ) * (338 : ℝ)) -
      v * Real.exp (-(1/150 : ℝ) * (338 : ℝ)) + o ≤ (507/1000 : ℝ)) ∧
  ((-411/1000 : ℝ) ≤ a * Real.exp (-(1/500 : ℝ) * (388 : ℝ)) +
      b * Real.exp (-(1/30 : ℝ) * (388 : ℝ)) - v * Real.exp (-(1/150 : ℝ) * (388 : ℝ)) +
      o ∧ a * Real.exp (-(1/500 : ℝ) * (388 : ℝ)) + b * Real.exp (-(1/30 : ℝ) * (388 : ℝ)) -
      v * Real.exp (-(1/150 : ℝ) * (388 : ℝ)) + o ≤ (429/1000 : ℝ)) ∧
  ((-69/200 : ℝ) ≤ a * Real.exp (-(1/500 : ℝ) * (438 : ℝ)) +
      b * Real.exp (-(1/30 : ℝ) * (438 : ℝ)) - v * Real.exp (-(1/150 : ℝ) * (438 : ℝ)) +
      o ∧ a * Real.exp (-(1/500 : ℝ) * (438 : ℝ)) + b * Real.exp (-(1/30 : ℝ) * (438 : ℝ)) -
      v * Real.exp (-(1/150 : ℝ) * (438 : ℝ)) + o ≤ (87/200 : ℝ)) ∧
  ((-63/200 : ℝ) ≤ a * Real.exp (-(1/500 : ℝ) * (488 : ℝ)) +
      b * Real.exp (-(1/30 : ℝ) * (488 : ℝ)) - v * Real.exp (-(1/150 : ℝ) * (488 : ℝ)) +
      o ∧ a * Real.exp (-(1/500 : ℝ) * (488 : ℝ)) + b * Real.exp (-(1/30 : ℝ) * (488 : ℝ)) -
      v * Real.exp (-(1/150 : ℝ) * (488 : ℝ)) + o ≤ (89/200 : ℝ)) ∧
  ((-32/125 : ℝ) ≤ a * Real.exp (-(1/500 : ℝ) * (538 : ℝ)) +
      b * Real.exp (-(1/30 : ℝ) * (538 : ℝ)) - v * Real.exp (-(1/150 : ℝ) * (538 : ℝ)) +
      o ∧ a * Real.exp (-(1/500 : ℝ) * (538 : ℝ)) + b * Real.exp (-(1/30 : ℝ) * (538 : ℝ)) -
      v * Real.exp (-(1/150 : ℝ) * (538 : ℝ)) + o ≤ (58/125 : ℝ)) ∧
  ((-89/250 : ℝ) ≤ a * Real.exp (-(1/500 : ℝ) * (584 : ℝ)) +
      b * Real.exp (-(1/30 : ℝ) * (584 : ℝ)) - v * Real.exp (-(1/150 : ℝ) * (584 : ℝ)) +
      o ∧ a * Real.exp (-(1/500 : ℝ) * (584 : ℝ)) + b * Real.exp (-(1/30 : ℝ) * (584 : ℝ)) -
      v * Real.exp (-(1/150 : ℝ) * (584 : ℝ)) + o ≤ (43/125 : ℝ))

private theorem check1 : claim1 := by
  unfold claim1
  have b0 : Box (Real.exp (-73/250 : ℝ)) (14935370719467/20000000000000 : ℝ) (9334606699667/12500000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-73/250 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b1 := Box.double (l:=(27883162315989/50000000000000 : ℝ)) (u:=(2788316231599/5000000000000 : ℝ)) (y:=(-73/125 : ℝ)) b0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b2 := Box.double (l:=(31098829629591/100000000000000 : ℝ)) (u:=(15549414814797/50000000000000 : ℝ)) (y:=(-146/125 : ℝ)) b1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b3 : Box (Real.exp (-(584 : ℝ) * (1/500 : ℝ))) (31098829629591/100000000000000 : ℝ) (15549414814797/50000000000000 : ℝ) := by
    rw [show -(584 : ℝ) * (1/500 : ℝ) = (-146/125 : ℝ) by norm_num]
    exact b2
  have b4 := Box.sub (l:=(34450585185203/50000000000000 : ℝ)) (u:=(68901170370409/100000000000000 : ℝ)) (Box.exactVal (1 : ℝ)) b3 (by norm_num) (by norm_num)
  have b5 := Box.mul (l:=(46182112387073/10000000000000 : ℝ)) (u:=(461821123870751/100000000000000 : ℝ)) (Box.exactVal (67026600765709/10000000000000 : ℝ)) b4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b6 : Box (Real.exp (-73/240 : ℝ)) (73773789988701/100000000000000 : ℝ) (36886894994351/50000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-73/240 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b7 := Box.double (l:=(54425720892969/100000000000000 : ℝ)) (u:=(13606430223243/25000000000000 : ℝ)) (y:=(-73/120 : ℝ)) b6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b8 := Box.double (l:=(29621590947193/100000000000000 : ℝ)) (u:=(29621590947197/100000000000000 : ℝ)) (y:=(-73/60 : ℝ)) b7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b9 := Box.double (l:=(2193596625607/25000000000000 : ℝ)) (u:=(8774386502431/100000000000000 : ℝ)) (y:=(-73/30 : ℝ)) b8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b10 := Box.double (l:=(769898584939/100000000000000 : ℝ)) (u:=(769898584941/100000000000000 : ℝ)) (y:=(-73/15 : ℝ)) b9 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b11 := Box.double (l:=(592743831/10000000000000 : ℝ)) (u:=(5927438311/100000000000000 : ℝ)) (y:=(-146/15 : ℝ)) b10 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b12 := Box.double (l:=(70269/20000000000000 : ℝ)) (u:=(175673/50000000000000 : ℝ)) (y:=(-292/15 : ℝ)) b11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b13 : Box (Real.exp (-(584 : ℝ) * (1/30 : ℝ))) (70269/20000000000000 : ℝ) (175673/50000000000000 : ℝ) := by
    rw [show -(584 : ℝ) * (1/30 : ℝ) = (-292/15 : ℝ) by norm_num]
    exact b12
  have b14 := Box.sub (l:=(49999999824327/50000000000000 : ℝ)) (u:=(19999999929731/20000000000000 : ℝ)) (Box.exactVal (1 : ℝ)) b13 (by norm_num) (by norm_num)
  have b15 := Box.mul (l:=(70763577522589/2000000000000 : ℝ)) (u:=(1769089438064743/50000000000000 : ℝ)) (Box.exactVal (35381788885607/1000000000000 : ℝ)) b14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b16 := Box.add (l:=(200000000000009/5000000000000 : ℝ)) (u:=(4000000000000237/100000000000000 : ℝ)) b5 b15 (by norm_num) (by norm_num)
  exact ⟨(67026600765709/10000000000000 : ℝ), (35381788885607/1000000000000 : ℝ), (59372078617261/5000000000000 : ℝ), (-4396960663087/2000000000000 : ℝ), by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, le_trans (by norm_num) b16.1, sample0, sample1, sample2, sample3, sample4, sample5, sample6, sample7, sample8, sample9, sample10, sample11, sample12, sample13, sample14, sample15, sample16⟩

theorem constraints : claim0 ∧ claim1 :=
  ⟨check0, check1⟩

end Generated
#print axioms Generated.constraints
