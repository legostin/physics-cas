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
  ∀ p : Finset ℕ, p ⊆ s → (∀ i ∈ p, m i ≤ (1/300 : ℝ) ∨ (1/75 : ℝ) ≤ m i) →
  |Layered.readAt s m w v o (1/150 : ℝ) (0 : ℝ) - (10 : ℝ)| ≤ (106/5 : ℝ) →
  |Layered.readAt s m w v o (1/150 : ℝ) (238 : ℝ) - (51/500 : ℝ)| ≤ (69/100 : ℝ) →
  |Layered.readAt s m w v o (1/150 : ℝ) (388 : ℝ) - (9/1000 : ℝ)| ≤ (21/50 : ℝ) →
  |Layered.readAt s m w v o (1/150 : ℝ) (584 : ℝ) - (-3/500 : ℝ)| ≤ (7/20 : ℝ) →
  (∑ i ∈ p, w i * Layered.dropAt (584 : ℝ) (m i)) ≤ (2776377/25000 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  intro s m w v o hm hw p sub off h0 h1 h2 h3
  have h := Layered.finite_errors (M:=(1/150 : ℝ)) (b:=(238 : ℝ)) (c:=(388 : ℝ)) (d:=(584 : ℝ)) s m w v o
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hm hw p sub (1/300 : ℝ) (1/75 : ℝ) (by norm_num) (by norm_num) (by norm_num) off
    (10 : ℝ) (51/500 : ℝ) (9/1000 : ℝ) (-3/500 : ℝ) (106/5 : ℝ) (69/100 : ℝ) (21/50 : ℝ) (7/20 : ℝ) h0 h1 h2 h3
  have b0 : Box (Real.exp (173/600 : ℝ)) (8338762274983/6250000000000 : ℝ) (133420196399729/100000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(173/600 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b1 := Box.double (l:=(178009488073419/100000000000000 : ℝ)) (u:=(178009488073423/100000000000000 : ℝ)) (y:=(173/300 : ℝ)) b0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b2 := Box.double (l:=(316873778441607/100000000000000 : ℝ)) (u:=(158436889220811/50000000000000 : ℝ)) (y:=(173/150 : ℝ)) b1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b3 := Box.double (l:=(502044957319303/50000000000000 : ℝ)) (u:=(502044957319351/50000000000000 : ℝ)) (y:=(173/75 : ℝ)) b2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b4 : Box (Real.exp (((584 : ℝ) - (238 : ℝ)) * (1/150 : ℝ))) (502044957319303/50000000000000 : ℝ) (502044957319351/50000000000000 : ℝ) := by
    rw [show ((584 : ℝ) - (238 : ℝ)) * (1/150 : ℝ) = (173/75 : ℝ) by norm_num]
    exact b3
  have b5 := Box.mul (l:=(59743349920997057/25000000000000 : ℝ)) (u:=(59743349921002769/25000000000000 : ℝ)) (Box.exactVal (238 : ℝ)) b4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b6 : Box (Real.exp (-73/150 : ℝ)) (61467188942979/100000000000000 : ℝ) (3073359447149/5000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-73/150 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b7 := Box.double (l:=(18891076582759/50000000000000 : ℝ)) (u:=(37782153165521/100000000000000 : ℝ)) (y:=(-73/75 : ℝ)) b6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b8 := Box.double (l:=(7137455489113/50000000000000 : ℝ)) (u:=(14274910978229/100000000000000 : ℝ)) (y:=(-146/75 : ℝ)) b7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b9 := Box.double (l:=(1018865417181/50000000000000 : ℝ)) (u:=(509432708591/25000000000000 : ℝ)) (y:=(-292/75 : ℝ)) b8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b10 : Box (Real.exp (-(584 : ℝ) * (1/150 : ℝ))) (1018865417181/50000000000000 : ℝ) (509432708591/25000000000000 : ℝ) := by
    rw [show -(584 : ℝ) * (1/150 : ℝ) = (-292/75 : ℝ) by norm_num]
    exact b9
  have b11 := Box.sub (l:=(24490567291409/25000000000000 : ℝ)) (u:=(48981134582819/50000000000000 : ℝ)) (Box.exactVal (1 : ℝ)) b10 (by norm_num) (by norm_num)
  have b12 := Box.mul (l:=(117051882516349839/50000000000000 : ℝ)) (u:=(234103765032726841/100000000000000 : ℝ)) b5 b11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b13 : Box (Real.exp (-119/300 : ℝ)) (67255817433057/100000000000000 : ℝ) (33627908716529/50000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-119/300 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b14 := Box.double (l:=(22616724892943/50000000000000 : ℝ)) (u:=(45233449785889/100000000000000 : ℝ)) (y:=(-119/150 : ℝ)) b13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b15 := Box.double (l:=(10230324897661/50000000000000 : ℝ)) (u:=(10230324897663/50000000000000 : ℝ)) (y:=(-119/75 : ℝ)) b14 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b16 : Box (Real.exp (-(238 : ℝ) * (1/150 : ℝ))) (10230324897661/50000000000000 : ℝ) (10230324897663/50000000000000 : ℝ) := by
    rw [show -(238 : ℝ) * (1/150 : ℝ) = (-119/75 : ℝ) by norm_num]
    exact b15
  have b17 := Box.sub (l:=(39769675102337/50000000000000 : ℝ)) (u:=(39769675102339/50000000000000 : ℝ)) (Box.exactVal (1 : ℝ)) b16 (by norm_num) (by norm_num)
  have b18 := Box.mul (l:=(2903186282470601/6250000000000 : ℝ)) (u:=(2903186282470747/6250000000000 : ℝ)) (Box.exactVal (584 : ℝ)) b17 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b19 := Box.sub (l:=(93826392256583863/50000000000000 : ℝ)) (u:=(7506111380527889/4000000000000 : ℝ)) b12 b18 (by norm_num) (by norm_num)
  have b20 : Box (Real.exp (49/150 : ℝ)) (3465848217643/2500000000000 : ℝ) (138633928705721/100000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(49/150 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b21 := Box.double (l:=(96096830941913/50000000000000 : ℝ)) (u:=(19219366188383/10000000000000 : ℝ)) (y:=(49/75 : ℝ)) b20 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b22 := Box.double (l:=(46173004585393/12500000000000 : ℝ)) (u:=(9234600917079/2500000000000 : ℝ)) (y:=(98/75 : ℝ)) b21 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b23 : Box (Real.exp (((584 : ℝ) - (388 : ℝ)) * (1/150 : ℝ))) (46173004585393/12500000000000 : ℝ) (9234600917079/2500000000000 : ℝ) := by
    rw [show ((584 : ℝ) - (388 : ℝ)) * (1/150 : ℝ) = (98/75 : ℝ) by norm_num]
    exact b22
  have b24 := Box.mul (l:=(4478781444783121/3125000000000 : ℝ)) (u:=(895756288956663/625000000000 : ℝ)) (Box.exactVal (388 : ℝ)) b23 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b25 := Box.mul (l:=(7020025494846403/5000000000000 : ℝ)) (u:=(140400509896937009/100000000000000 : ℝ)) b24 b11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b26 : Box (Real.exp (-97/300 : ℝ)) (72373256996609/100000000000000 : ℝ) (7237325699661/10000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-97/300 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b27 := Box.double (l:=(13094720820743/25000000000000 : ℝ)) (u:=(26189441641487/50000000000000 : ℝ)) (y:=(-97/150 : ℝ)) b26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b28 := Box.double (l:=(428679283433/1562500000000 : ℝ)) (u:=(5487094827943/20000000000000 : ℝ)) (y:=(-97/75 : ℝ)) b27 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b29 := Box.double (l:=(1881763103177/25000000000000 : ℝ)) (u:=(752705241271/10000000000000 : ℝ)) (y:=(-194/75 : ℝ)) b28 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b30 : Box (Real.exp (-(388 : ℝ) * (1/150 : ℝ))) (1881763103177/25000000000000 : ℝ) (752705241271/10000000000000 : ℝ) := by
    rw [show -(388 : ℝ) * (1/150 : ℝ) = (-194/75 : ℝ) by norm_num]
    exact b29
  have b31 := Box.sub (l:=(9247294758729/10000000000000 : ℝ)) (u:=(23118236896823/25000000000000 : ℝ)) (Box.exactVal (1 : ℝ)) b30 (by norm_num) (by norm_num)
  have b32 := Box.mul (l:=(675052517387217/1250000000000 : ℝ)) (u:=(1687631293468079/3125000000000 : ℝ)) (Box.exactVal (584 : ℝ)) b31 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b33 := Box.sub (l:=(21599077126487383/25000000000000 : ℝ)) (u:=(86396308505959649/100000000000000 : ℝ)) b25 b32 (by norm_num) (by norm_num)
  have b34 := Box.div (l:=(108600001411069/50000000000000 : ℝ)) (u:=(108600001411099/50000000000000 : ℝ)) b19 b33 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b35 := Box.div (l:=(20298465644509/25000000000000 : ℝ)) (u:=(40596931289021/50000000000000 : ℝ)) b17 b11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b36 := Box.div (l:=(5899780878323/6250000000000 : ℝ)) (u:=(94396494053173/100000000000000 : ℝ)) b31 b11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b37 := Box.mul (l:=(5125729693687/2500000000000 : ℝ)) (u:=(51257296936887/25000000000000 : ℝ)) b34 b36 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b38 := Box.sub (l:=(-15479415646189/12500000000000 : ℝ)) (u:=(-61917662584719/50000000000000 : ℝ)) b35 b37 (by norm_num) (by norm_num)
  have b39 := Box.sub (l:=(-58600001411099/50000000000000 : ℝ)) (u:=(-58600001411069/50000000000000 : ℝ)) (Box.exactVal (1 : ℝ)) b34 (by norm_num) (by norm_num)
  have b40 := Box.sub (l:=(165883058681/2500000000000 : ℝ)) (u:=(3317661173687/50000000000000 : ℝ)) b39 b38 (by norm_num) (by norm_num)
  have b41 := Box.times (l:=(165883058681/250000000000 : ℝ)) (u:=(3317661173687/5000000000000 : ℝ)) b40 (10 : ℝ) (by norm_num) (by norm_num)
  have b42 := Box.times (l:=(8791802110093/6250000000000 : ℝ)) (u:=(140668833764329/100000000000000 : ℝ)) (Box.absPos b40 (by norm_num)) (106/5 : ℝ) (by norm_num) (by norm_num)
  have b43 := Box.add (l:=(6469439288559/3125000000000 : ℝ)) (u:=(207022057238069/100000000000000 : ℝ)) b41 b42 (by norm_num) (by norm_num)
  have b44 := Box.absNeg (l:=(1 : ℝ)) (u:=(1 : ℝ)) (Box.exactVal (-1 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have b45 := Box.times (l:=(-51/500 : ℝ)) (u:=(-51/500 : ℝ)) (Box.exactVal (-1 : ℝ)) (51/500 : ℝ) (by norm_num) (by norm_num)
  have b46 := Box.times (l:=(69/100 : ℝ)) (u:=(69/100 : ℝ)) b44 (69/100 : ℝ) (by norm_num) (by norm_num)
  have b47 := Box.add (l:=(147/250 : ℝ)) (u:=(147/250 : ℝ)) b45 b46 (by norm_num) (by norm_num)
  have b48 := Box.times (l:=(1954800025399/100000000000000 : ℝ)) (u:=(9774000127/500000000000 : ℝ)) b34 (9/1000 : ℝ) (by norm_num) (by norm_num)
  have b49 := Box.times (l:=(91224001185297/100000000000000 : ℝ)) (u:=(22806000296331/25000000000000 : ℝ)) (Box.absPos b34 (by norm_num)) (21/50 : ℝ) (by norm_num) (by norm_num)
  have b50 := Box.add (l:=(11647350151337/12500000000000 : ℝ)) (u:=(23294700302681/25000000000000 : ℝ)) b48 b49 (by norm_num) (by norm_num)
  have b51 := Box.absNeg (l:=(61917662584719/50000000000000 : ℝ)) (u:=(15479415646189/12500000000000 : ℝ)) b38 (by norm_num) (by norm_num) (by norm_num)
  have b52 := Box.times (l:=(92876493877/12500000000000 : ℝ)) (u:=(371505975509/50000000000000 : ℝ)) b38 (-3/500 : ℝ) (by norm_num) (by norm_num)
  have b53 := Box.times (l:=(43342363809303/100000000000000 : ℝ)) (u:=(4334236380933/10000000000000 : ℝ)) b51 (7/20 : ℝ) (by norm_num) (by norm_num)
  have b54 := Box.add (l:=(44085375760319/100000000000000 : ℝ)) (u:=(11021343940087/25000000000000 : ℝ)) b52 b53 (by norm_num) (by norm_num)
  have b55 := Box.add (l:=(8306939288559/3125000000000 : ℝ)) (u:=(265822057238069/100000000000000 : ℝ)) b43 b47 (by norm_num) (by norm_num)
  have b56 := Box.add (l:=(44875107305573/12500000000000 : ℝ)) (u:=(359000858448793/100000000000000 : ℝ)) b55 b50 (by norm_num) (by norm_num)
  have b57 := Box.add (l:=(403086234204903/100000000000000 : ℝ)) (u:=(403086234209141/100000000000000 : ℝ)) b56 b54 (by norm_num) (by norm_num)
  have b58 : Box (Real.exp (-119/300 : ℝ)) (67255817433057/100000000000000 : ℝ) (33627908716529/50000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-119/300 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b59 := Box.double (l:=(22616724892943/50000000000000 : ℝ)) (u:=(45233449785889/100000000000000 : ℝ)) (y:=(-119/150 : ℝ)) b58 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b60 : Box (Real.exp (-(238 : ℝ) * (1/300 : ℝ))) (22616724892943/50000000000000 : ℝ) (45233449785889/100000000000000 : ℝ) := by
    rw [show -(238 : ℝ) * (1/300 : ℝ) = (-119/150 : ℝ) by norm_num]
    exact b59
  have b61 := Box.sub (l:=(54766550214111/100000000000000 : ℝ)) (u:=(27383275107057/50000000000000 : ℝ)) (Box.exactVal (1 : ℝ)) b60 (by norm_num) (by norm_num)
  have b62 : Box (Real.exp (-73/150 : ℝ)) (61467188942979/100000000000000 : ℝ) (3073359447149/5000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-73/150 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b63 := Box.double (l:=(18891076582759/50000000000000 : ℝ)) (u:=(37782153165521/100000000000000 : ℝ)) (y:=(-73/75 : ℝ)) b62 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b64 := Box.double (l:=(7137455489113/50000000000000 : ℝ)) (u:=(14274910978229/100000000000000 : ℝ)) (y:=(-146/75 : ℝ)) b63 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b65 : Box (Real.exp (-(584 : ℝ) * (1/300 : ℝ))) (7137455489113/50000000000000 : ℝ) (14274910978229/100000000000000 : ℝ) := by
    rw [show -(584 : ℝ) * (1/300 : ℝ) = (-146/75 : ℝ) by norm_num]
    exact b64
  have b66 := Box.sub (l:=(85725089021771/100000000000000 : ℝ)) (u:=(42862544510887/50000000000000 : ℝ)) (Box.exactVal (1 : ℝ)) b65 (by norm_num) (by norm_num)
  have b67 := Box.div (l:=(31943128224807/50000000000000 : ℝ)) (u:=(63886256449621/100000000000000 : ℝ)) b61 b66 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b68 : Box (Real.exp (-97/300 : ℝ)) (72373256996609/100000000000000 : ℝ) (7237325699661/10000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-97/300 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b69 := Box.double (l:=(13094720820743/25000000000000 : ℝ)) (u:=(26189441641487/50000000000000 : ℝ)) (y:=(-97/150 : ℝ)) b68 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b70 := Box.double (l:=(428679283433/1562500000000 : ℝ)) (u:=(5487094827943/20000000000000 : ℝ)) (y:=(-97/75 : ℝ)) b69 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b71 : Box (Real.exp (-(388 : ℝ) * (1/300 : ℝ))) (428679283433/1562500000000 : ℝ) (5487094827943/20000000000000 : ℝ) := by
    rw [show -(388 : ℝ) * (1/300 : ℝ) = (-97/75 : ℝ) by norm_num]
    exact b70
  have b72 := Box.sub (l:=(14512905172057/20000000000000 : ℝ)) (u:=(1133820716567/1562500000000 : ℝ)) (Box.exactVal (1 : ℝ)) b71 (by norm_num) (by norm_num)
  have b73 := Box.div (l:=(16929588919261/20000000000000 : ℝ)) (u:=(84647944596313/100000000000000 : ℝ)) b72 b66 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b74 := Box.mul (l:=(22981917256507/12500000000000 : ℝ)) (u:=(1470842704417/800000000000 : ℝ)) b34 b73 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b75 := Box.sub (l:=(-119969081602511/100000000000000 : ℝ)) (u:=(-23993816320487/20000000000000 : ℝ)) b67 b74 (by norm_num) (by norm_num)
  have b76 := Box.sub (l:=(3866243566927/100000000000000 : ℝ)) (u:=(3866243567077/100000000000000 : ℝ)) b75 b38 (by norm_num) (by norm_num)
  have b77 : Box (Real.exp (-119/300 : ℝ)) (67255817433057/100000000000000 : ℝ) (33627908716529/50000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-119/300 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b78 := Box.double (l:=(22616724892943/50000000000000 : ℝ)) (u:=(45233449785889/100000000000000 : ℝ)) (y:=(-119/150 : ℝ)) b77 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b79 := Box.double (l:=(10230324897661/50000000000000 : ℝ)) (u:=(10230324897663/50000000000000 : ℝ)) (y:=(-119/75 : ℝ)) b78 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b80 := Box.double (l:=(1046595475117/25000000000000 : ℝ)) (u:=(418638190047/10000000000000 : ℝ)) (y:=(-238/75 : ℝ)) b79 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b81 : Box (Real.exp (-(238 : ℝ) * (1/75 : ℝ))) (1046595475117/25000000000000 : ℝ) (418638190047/10000000000000 : ℝ) := by
    rw [show -(238 : ℝ) * (1/75 : ℝ) = (-238/75 : ℝ) by norm_num]
    exact b80
  have b82 := Box.sub (l:=(9581361809953/10000000000000 : ℝ)) (u:=(23953404524883/25000000000000 : ℝ)) (Box.exactVal (1 : ℝ)) b81 (by norm_num) (by norm_num)
  have b83 : Box (Real.exp (-73/150 : ℝ)) (61467188942979/100000000000000 : ℝ) (3073359447149/5000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-73/150 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b84 := Box.double (l:=(18891076582759/50000000000000 : ℝ)) (u:=(37782153165521/100000000000000 : ℝ)) (y:=(-73/75 : ℝ)) b83 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b85 := Box.double (l:=(7137455489113/50000000000000 : ℝ)) (u:=(14274910978229/100000000000000 : ℝ)) (y:=(-146/75 : ℝ)) b84 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b86 := Box.double (l:=(1018865417181/50000000000000 : ℝ)) (u:=(509432708591/25000000000000 : ℝ)) (y:=(-292/75 : ℝ)) b85 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b87 := Box.double (l:=(41523469533/100000000000000 : ℝ)) (u:=(20761734767/50000000000000 : ℝ)) (y:=(-584/75 : ℝ)) b86 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b88 : Box (Real.exp (-(584 : ℝ) * (1/75 : ℝ))) (41523469533/100000000000000 : ℝ) (20761734767/50000000000000 : ℝ) := by
    rw [show -(584 : ℝ) * (1/75 : ℝ) = (-584/75 : ℝ) by norm_num]
    exact b87
  have b89 := Box.sub (l:=(49979238265233/50000000000000 : ℝ)) (u:=(99958476530467/100000000000000 : ℝ)) (Box.exactVal (1 : ℝ)) b88 (by norm_num) (by norm_num)
  have b90 := Box.div (l:=(47926709882541/50000000000000 : ℝ)) (u:=(47926709882543/50000000000000 : ℝ)) b82 b89 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b91 : Box (Real.exp (-97/300 : ℝ)) (72373256996609/100000000000000 : ℝ) (7237325699661/10000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-97/300 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b92 := Box.double (l:=(13094720820743/25000000000000 : ℝ)) (u:=(26189441641487/50000000000000 : ℝ)) (y:=(-97/150 : ℝ)) b91 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b93 := Box.double (l:=(428679283433/1562500000000 : ℝ)) (u:=(5487094827943/20000000000000 : ℝ)) (y:=(-97/75 : ℝ)) b92 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b94 := Box.double (l:=(1881763103177/25000000000000 : ℝ)) (u:=(752705241271/10000000000000 : ℝ)) (y:=(-194/75 : ℝ)) b93 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b95 := Box.double (l:=(141641295059/25000000000000 : ℝ)) (u:=(566565180237/100000000000000 : ℝ)) (y:=(-388/75 : ℝ)) b94 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b96 : Box (Real.exp (-(388 : ℝ) * (1/75 : ℝ))) (141641295059/25000000000000 : ℝ) (566565180237/100000000000000 : ℝ) := by
    rw [show -(388 : ℝ) * (1/75 : ℝ) = (-388/75 : ℝ) by norm_num]
    exact b95
  have b97 := Box.sub (l:=(99433434819763/100000000000000 : ℝ)) (u:=(24858358704941/25000000000000 : ℝ)) (Box.exactVal (1 : ℝ)) b96 (by norm_num) (by norm_num)
  have b98 := Box.div (l:=(24868685045799/25000000000000 : ℝ)) (u:=(49737370091599/50000000000000 : ℝ)) b97 b89 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b99 := Box.mul (l:=(6751848077663/3125000000000 : ℝ)) (u:=(216059138485281/100000000000000 : ℝ)) b34 b98 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b100 := Box.sub (l:=(-120205718720199/100000000000000 : ℝ)) (u:=(-12020571872013/10000000000000 : ℝ)) b90 b99 (by norm_num) (by norm_num)
  have b101 := Box.sub (l:=(3629606449239/100000000000000 : ℝ)) (u:=(1814803224691/50000000000000 : ℝ)) b100 b38 (by norm_num) (by norm_num)
  exact h.trans (Box.quotient (r:=(2776377/25000 : ℝ)) b57 b76 b101 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

theorem constraints : claim0 :=
  check0

end Generated
#print axioms Generated.constraints
