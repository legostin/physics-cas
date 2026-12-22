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
  ∀ p : Finset ℕ, p ⊆ s → (∀ i ∈ p, m i ≤ (1/200 : ℝ) ∨ (1/50 : ℝ) ≤ m i) →
  |Layered.readAt s m w v o (1/100 : ℝ) (0 : ℝ) - (37 : ℝ)| ≤ (1/1000 : ℝ) →
  |Layered.readAt s m w v o (1/100 : ℝ) (100 : ℝ) - (37 : ℝ)| ≤ (1/1000 : ℝ) →
  |Layered.readAt s m w v o (1/100 : ℝ) (230 : ℝ) - (37 : ℝ)| ≤ (1/1000 : ℝ) →
  |Layered.readAt s m w v o (1/100 : ℝ) (330 : ℝ) - (37 : ℝ)| ≤ (1/1000 : ℝ) →
  (∑ i ∈ p, w i * Layered.dropAt (330 : ℝ) (m i)) ≤ (10917/100000 : ℝ)

private theorem check0 : claim0 := by
  unfold claim0
  intro s m w v o hm hw p sub off h0 h1 h2 h3
  have h := Layered.finite_errors (M:=(1/100 : ℝ)) (b:=(100 : ℝ)) (c:=(230 : ℝ)) (d:=(330 : ℝ)) s m w v o
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hm hw p sub (1/200 : ℝ) (1/50 : ℝ) (by norm_num) (by norm_num) (by norm_num) off
    (37 : ℝ) (37 : ℝ) (37 : ℝ) (37 : ℝ) (1/1000 : ℝ) (1/1000 : ℝ) (1/1000 : ℝ) (1/1000 : ℝ) h0 h1 h2 h3
  have b0 : Box (Real.exp (23/80 : ℝ)) (416590810051/312500000000 : ℝ) (133309059216321/100000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(23/80 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b1 := Box.double (l:=(177713052691403/100000000000000 : ℝ)) (u:=(88856526345703/50000000000000 : ℝ)) (y:=(23/40 : ℝ)) b0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b2 := Box.double (l:=(315819290968973/100000000000000 : ℝ)) (u:=(63163858193797/20000000000000 : ℝ)) (y:=(23/20 : ℝ)) b1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b3 := Box.double (l:=(124677280685181/12500000000000 : ℝ)) (u:=(39896729819261/4000000000000 : ℝ)) (y:=(23/10 : ℝ)) b2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b4 : Box (Real.exp (((330 : ℝ) - (100 : ℝ)) * (1/100 : ℝ))) (124677280685181/12500000000000 : ℝ) (39896729819261/4000000000000 : ℝ) := by
    rw [show ((330 : ℝ) - (100 : ℝ)) * (1/100 : ℝ) = (23/10 : ℝ) by norm_num]
    exact b3
  have b5 := Box.mul (l:=(124677280685181/125000000000 : ℝ)) (u:=(39896729819261/40000000000 : ℝ)) (Box.exactVal (100 : ℝ)) b4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b6 : Box (Real.exp (-33/80 : ℝ)) (66199319669083/100000000000000 : ℝ) (16549829917271/25000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-33/80 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b7 := Box.double (l:=(21911749623247/50000000000000 : ℝ)) (u:=(1369484351453/3125000000000 : ℝ)) (y:=(-33/40 : ℝ)) b6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b8 := Box.double (l:=(9602495431037/50000000000000 : ℝ)) (u:=(19204990862077/100000000000000 : ℝ)) (y:=(-33/20 : ℝ)) b7 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b9 := Box.double (l:=(3688316740123/100000000000000 : ℝ)) (u:=(29506533921/800000000000 : ℝ)) (y:=(-33/10 : ℝ)) b8 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b10 : Box (Real.exp (-(330 : ℝ) * (1/100 : ℝ))) (3688316740123/100000000000000 : ℝ) (29506533921/800000000000 : ℝ) := by
    rw [show -(330 : ℝ) * (1/100 : ℝ) = (-33/10 : ℝ) by norm_num]
    exact b9
  have b11 := Box.sub (l:=(770493466079/800000000000 : ℝ)) (u:=(96311683259877/100000000000000 : ℝ)) (Box.exactVal (1 : ℝ)) b10 (by norm_num) (by norm_num)
  have b12 := Box.mul (l:=(24015757534107367/25000000000000 : ℝ)) (u:=(600393938352743/625000000000 : ℝ)) b5 b11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b13 : Box (Real.exp (-1/2 : ℝ)) (60653065971263/100000000000000 : ℝ) (947704155801/1562500000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-1/2 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b14 := Box.double (l:=(36787944117143/100000000000000 : ℝ)) (u:=(18393972058573/50000000000000 : ℝ)) (y:=(-1 : ℝ)) b13 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b15 : Box (Real.exp (-(100 : ℝ) * (1/100 : ℝ))) (36787944117143/100000000000000 : ℝ) (18393972058573/50000000000000 : ℝ) := by
    rw [show -(100 : ℝ) * (1/100 : ℝ) = (-1 : ℝ) by norm_num]
    exact b14
  have b16 := Box.sub (l:=(31606027941427/50000000000000 : ℝ)) (u:=(63212055882857/100000000000000 : ℝ)) (Box.exactVal (1 : ℝ)) b15 (by norm_num) (by norm_num)
  have b17 := Box.mul (l:=(1042998922067091/5000000000000 : ℝ)) (u:=(2085997844134281/10000000000000 : ℝ)) (Box.exactVal (330 : ℝ)) b16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b18 := Box.sub (l:=(37601525847543329/50000000000000 : ℝ)) (u:=(3760152584754853/5000000000000 : ℝ)) b12 b17 (by norm_num) (by norm_num)
  have b19 : Box (Real.exp (1/2 : ℝ)) (41218031767503/25000000000000 : ℝ) (164872127070013/100000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(1/2 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b20 := Box.double (l:=(271828182845901/100000000000000 : ℝ)) (u:=(135914091422953/50000000000000 : ℝ)) (y:=(1 : ℝ)) b19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b21 : Box (Real.exp (((330 : ℝ) - (230 : ℝ)) * (1/100 : ℝ))) (271828182845901/100000000000000 : ℝ) (135914091422953/50000000000000 : ℝ) := by
    rw [show ((330 : ℝ) - (230 : ℝ)) * (1/100 : ℝ) = (1 : ℝ) by norm_num]
    exact b20
  have b22 := Box.mul (l:=(6252048205455723/10000000000000 : ℝ)) (u:=(3126024102727919/5000000000000 : ℝ)) (Box.exactVal (230 : ℝ)) b21 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b23 := Box.mul (l:=(60214528648932149/100000000000000 : ℝ)) (u:=(15053632162233627/25000000000000 : ℝ)) b22 b11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b24 : Box (Real.exp (-23/80 : ℝ)) (37506828338549/50000000000000 : ℝ) (75013656677099/100000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-23/80 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b25 := Box.double (l:=(11254097376139/20000000000000 : ℝ)) (u:=(56270486880697/100000000000000 : ℝ)) (y:=(-23/40 : ℝ)) b24 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b26 := Box.double (l:=(1978979808619/6250000000000 : ℝ)) (u:=(31663676937907/100000000000000 : ℝ)) (y:=(-23/20 : ℝ)) b25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b27 := Box.double (l:=(10025884372279/100000000000000 : ℝ)) (u:=(5012942186141/50000000000000 : ℝ)) (y:=(-23/10 : ℝ)) b26 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b28 : Box (Real.exp (-(230 : ℝ) * (1/100 : ℝ))) (10025884372279/100000000000000 : ℝ) (5012942186141/50000000000000 : ℝ) := by
    rw [show -(230 : ℝ) * (1/100 : ℝ) = (-23/10 : ℝ) by norm_num]
    exact b27
  have b29 := Box.sub (l:=(44987057813859/50000000000000 : ℝ)) (u:=(89974115627721/100000000000000 : ℝ)) (Box.exactVal (1 : ℝ)) b28 (by norm_num) (by norm_num)
  have b30 := Box.mul (l:=(1484572907857347/5000000000000 : ℝ)) (u:=(2969145815714793/10000000000000 : ℝ)) (Box.exactVal (330 : ℝ)) b29 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b31 := Box.sub (l:=(30523070491784219/100000000000000 : ℝ)) (u:=(1907691905736723/6250000000000 : ℝ)) b23 b30 (by norm_num) (by norm_num)
  have b32 := Box.div (l:=(246381017648013/100000000000000 : ℝ)) (u:=(9855240705923/4000000000000 : ℝ)) b18 b31 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b33 := Box.div (l:=(32816400743557/50000000000000 : ℝ)) (u:=(820410018589/1250000000000 : ℝ)) b16 b11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b34 := Box.div (l:=(9341973121261/10000000000000 : ℝ)) (u:=(11677466401577/12500000000000 : ℝ)) b29 b11 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b35 := Box.mul (l:=(115084242222833/50000000000000 : ℝ)) (u:=(11508424222287/5000000000000 : ℝ)) b32 b34 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b36 := Box.sub (l:=(-82267841479313/50000000000000 : ℝ)) (u:=(-82267841479273/50000000000000 : ℝ)) b33 b35 (by norm_num) (by norm_num)
  have b37 := Box.sub (l:=(-5855240705923/4000000000000 : ℝ)) (u:=(-146381017648013/100000000000000 : ℝ)) (Box.exactVal (1 : ℝ)) b32 (by norm_num) (by norm_num)
  have b38 := Box.sub (l:=(18154665310471/100000000000000 : ℝ)) (u:=(18154665310613/100000000000000 : ℝ)) b37 b36 (by norm_num) (by norm_num)
  have b39 := Box.times (l:=(671722616487427/100000000000000 : ℝ)) (u:=(671722616492681/100000000000000 : ℝ)) b38 (37 : ℝ) (by norm_num) (by norm_num)
  have b40 := Box.times (l:=(1815466531/10000000000000 : ℝ)) (u:=(18154665311/100000000000000 : ℝ)) (Box.absPos b38 (by norm_num)) (1/1000 : ℝ) (by norm_num) (by norm_num)
  have b41 := Box.add (l:=(671740771152737/100000000000000 : ℝ)) (u:=(83967596394749/12500000000000 : ℝ)) b39 b40 (by norm_num) (by norm_num)
  have b42 := Box.absNeg (l:=(1 : ℝ)) (u:=(1 : ℝ)) (Box.exactVal (-1 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have b43 := Box.times (l:=(-37 : ℝ)) (u:=(-37 : ℝ)) (Box.exactVal (-1 : ℝ)) (37 : ℝ) (by norm_num) (by norm_num)
  have b44 := Box.times (l:=(1/1000 : ℝ)) (u:=(1/1000 : ℝ)) b42 (1/1000 : ℝ) (by norm_num) (by norm_num)
  have b45 := Box.add (l:=(-36999/1000 : ℝ)) (u:=(-36999/1000 : ℝ)) b43 b44 (by norm_num) (by norm_num)
  have b46 := Box.times (l:=(9116097652976481/100000000000000 : ℝ)) (u:=(364643906119151/4000000000000 : ℝ)) b32 (37 : ℝ) (by norm_num) (by norm_num)
  have b47 := Box.times (l:=(15398813603/6250000000000 : ℝ)) (u:=(246381017649/100000000000000 : ℝ)) (Box.absPos b32 (by norm_num)) (1/1000 : ℝ) (by norm_num) (by norm_num)
  have b48 := Box.add (l:=(9116344033994129/100000000000000 : ℝ)) (u:=(1139543004249553/12500000000000 : ℝ)) b46 b47 (by norm_num) (by norm_num)
  have b49 := Box.absNeg (l:=(82267841479273/50000000000000 : ℝ)) (u:=(82267841479313/50000000000000 : ℝ)) b36 (by norm_num) (by norm_num) (by norm_num)
  have b50 := Box.times (l:=(-3043910134734581/50000000000000 : ℝ)) (u:=(-3043910134733101/50000000000000 : ℝ)) b36 (37 : ℝ) (by norm_num) (by norm_num)
  have b51 := Box.times (l:=(82267841479/50000000000000 : ℝ)) (u:=(164535682959/100000000000000 : ℝ)) b49 (1/1000 : ℝ) (by norm_num) (by norm_num)
  have b52 := Box.add (l:=(-1521913933446551/25000000000000 : ℝ)) (u:=(-6087655733783243/100000000000000 : ℝ)) b50 b51 (by norm_num) (by norm_num)
  have b53 := Box.add (l:=(-3028159228847263/100000000000000 : ℝ)) (u:=(-378519903605251/12500000000000 : ℝ)) b41 b45 (by norm_num) (by norm_num)
  have b54 := Box.add (l:=(3044092402573433/50000000000000 : ℝ)) (u:=(380511550322151/6250000000000 : ℝ)) b53 b48 (by norm_num) (by norm_num)
  have b55 := Box.add (l:=(264535680331/50000000000000 : ℝ)) (u:=(529071371173/100000000000000 : ℝ)) b54 b52 (by norm_num) (by norm_num)
  have b56 : Box (Real.exp (-1/2 : ℝ)) (60653065971263/100000000000000 : ℝ) (947704155801/1562500000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-1/2 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b57 : Box (Real.exp (-(100 : ℝ) * (1/200 : ℝ))) (60653065971263/100000000000000 : ℝ) (947704155801/1562500000000 : ℝ) := by
    rw [show -(100 : ℝ) * (1/200 : ℝ) = (-1/2 : ℝ) by norm_num]
    exact b56
  have b58 := Box.sub (l:=(614795844199/1562500000000 : ℝ)) (u:=(39346934028737/100000000000000 : ℝ)) (Box.exactVal (1 : ℝ)) b57 (by norm_num) (by norm_num)
  have b59 : Box (Real.exp (-33/80 : ℝ)) (66199319669083/100000000000000 : ℝ) (16549829917271/25000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-33/80 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b60 := Box.double (l:=(21911749623247/50000000000000 : ℝ)) (u:=(1369484351453/3125000000000 : ℝ)) (y:=(-33/40 : ℝ)) b59 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b61 := Box.double (l:=(9602495431037/50000000000000 : ℝ)) (u:=(19204990862077/100000000000000 : ℝ)) (y:=(-33/20 : ℝ)) b60 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b62 : Box (Real.exp (-(330 : ℝ) * (1/200 : ℝ))) (9602495431037/50000000000000 : ℝ) (19204990862077/100000000000000 : ℝ) := by
    rw [show -(330 : ℝ) * (1/200 : ℝ) = (-33/20 : ℝ) by norm_num]
    exact b61
  have b63 := Box.sub (l:=(80795009137923/100000000000000 : ℝ)) (u:=(40397504568963/50000000000000 : ℝ)) (Box.exactVal (1 : ℝ)) b62 (by norm_num) (by norm_num)
  have b64 := Box.div (l:=(48699708618841/100000000000000 : ℝ)) (u:=(9739941723769/20000000000000 : ℝ)) b58 b63 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b65 : Box (Real.exp (-23/80 : ℝ)) (37506828338549/50000000000000 : ℝ) (75013656677099/100000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-23/80 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b66 := Box.double (l:=(11254097376139/20000000000000 : ℝ)) (u:=(56270486880697/100000000000000 : ℝ)) (y:=(-23/40 : ℝ)) b65 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b67 := Box.double (l:=(1978979808619/6250000000000 : ℝ)) (u:=(31663676937907/100000000000000 : ℝ)) (y:=(-23/20 : ℝ)) b66 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b68 : Box (Real.exp (-(230 : ℝ) * (1/200 : ℝ))) (1978979808619/6250000000000 : ℝ) (31663676937907/100000000000000 : ℝ) := by
    rw [show -(230 : ℝ) * (1/200 : ℝ) = (-23/20 : ℝ) by norm_num]
    exact b67
  have b69 := Box.sub (l:=(68336323062093/100000000000000 : ℝ)) (u:=(4271020191381/6250000000000 : ℝ)) (Box.exactVal (1 : ℝ)) b68 (by norm_num) (by norm_num)
  have b70 := Box.div (l:=(10572485199153/12500000000000 : ℝ)) (u:=(5286242599577/6250000000000 : ℝ)) b69 b63 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b71 := Box.mul (l:=(208388772994869/100000000000000 : ℝ)) (u:=(104194386497471/50000000000000 : ℝ)) b32 b70 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b72 := Box.sub (l:=(-159689064376101/100000000000000 : ℝ)) (u:=(-19961133047003/12500000000000 : ℝ)) b64 b71 (by norm_num) (by norm_num)
  have b73 := Box.sub (l:=(969323716489/20000000000000 : ℝ)) (u:=(2423309291301/50000000000000 : ℝ)) b72 b36 (by norm_num) (by norm_num)
  have b74 : Box (Real.exp (-1/2 : ℝ)) (60653065971263/100000000000000 : ℝ) (947704155801/1562500000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-1/2 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b75 := Box.double (l:=(36787944117143/100000000000000 : ℝ)) (u:=(18393972058573/50000000000000 : ℝ)) (y:=(-1 : ℝ)) b74 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b76 := Box.double (l:=(676676416183/5000000000000 : ℝ)) (u:=(13533528323663/100000000000000 : ℝ)) (y:=(-2 : ℝ)) b75 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b77 : Box (Real.exp (-(100 : ℝ) * (1/50 : ℝ))) (676676416183/5000000000000 : ℝ) (13533528323663/100000000000000 : ℝ) := by
    rw [show -(100 : ℝ) * (1/50 : ℝ) = (-2 : ℝ) by norm_num]
    exact b76
  have b78 := Box.sub (l:=(86466471676337/100000000000000 : ℝ)) (u:=(4323323583817/5000000000000 : ℝ)) (Box.exactVal (1 : ℝ)) b77 (by norm_num) (by norm_num)
  have b79 : Box (Real.exp (-33/80 : ℝ)) (66199319669083/100000000000000 : ℝ) (16549829917271/25000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-33/80 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b80 := Box.double (l:=(21911749623247/50000000000000 : ℝ)) (u:=(1369484351453/3125000000000 : ℝ)) (y:=(-33/40 : ℝ)) b79 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b81 := Box.double (l:=(9602495431037/50000000000000 : ℝ)) (u:=(19204990862077/100000000000000 : ℝ)) (y:=(-33/20 : ℝ)) b80 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b82 := Box.double (l:=(3688316740123/100000000000000 : ℝ)) (u:=(29506533921/800000000000 : ℝ)) (y:=(-33/10 : ℝ)) b81 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b83 := Box.double (l:=(68018401877/50000000000000 : ℝ)) (u:=(27207360751/20000000000000 : ℝ)) (y:=(-33/5 : ℝ)) b82 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b84 : Box (Real.exp (-(330 : ℝ) * (1/50 : ℝ))) (68018401877/50000000000000 : ℝ) (27207360751/20000000000000 : ℝ) := by
    rw [show -(330 : ℝ) * (1/50 : ℝ) = (-33/5 : ℝ) by norm_num]
    exact b83
  have b85 := Box.sub (l:=(19972792639249/20000000000000 : ℝ)) (u:=(49931981598123/50000000000000 : ℝ)) (Box.exactVal (1 : ℝ)) b84 (by norm_num) (by norm_num)
  have b86 := Box.div (l:=(10823032266707/12500000000000 : ℝ)) (u:=(86584258133661/100000000000000 : ℝ)) b78 b85 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b87 : Box (Real.exp (-23/80 : ℝ)) (37506828338549/50000000000000 : ℝ) (75013656677099/100000000000000 : ℝ) := by
    have h := abs_le.mp (Real.exp_bound (x:=(-23/80 : ℝ)) (n:=16) (by norm_num) (by decide))
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    constructor <;> linarith only [h.1,h.2]
  have b88 := Box.double (l:=(11254097376139/20000000000000 : ℝ)) (u:=(56270486880697/100000000000000 : ℝ)) (y:=(-23/40 : ℝ)) b87 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b89 := Box.double (l:=(1978979808619/6250000000000 : ℝ)) (u:=(31663676937907/100000000000000 : ℝ)) (y:=(-23/20 : ℝ)) b88 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b90 := Box.double (l:=(10025884372279/100000000000000 : ℝ)) (u:=(5012942186141/50000000000000 : ℝ)) (y:=(-23/10 : ℝ)) b89 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b91 := Box.double (l:=(1005183574463/100000000000000 : ℝ)) (u:=(15705993351/1562500000000 : ℝ)) (y:=(-23/5 : ℝ)) b90 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b92 : Box (Real.exp (-(230 : ℝ) * (1/50 : ℝ))) (1005183574463/100000000000000 : ℝ) (15705993351/1562500000000 : ℝ) := by
    rw [show -(230 : ℝ) * (1/50 : ℝ) = (-23/5 : ℝ) by norm_num]
    exact b91
  have b93 := Box.sub (l:=(1546794006649/1562500000000 : ℝ)) (u:=(98994816425537/100000000000000 : ℝ)) (Box.exactVal (1 : ℝ)) b92 (by norm_num) (by norm_num)
  have b94 := Box.div (l:=(3097802164349/3125000000000 : ℝ)) (u:=(99129669259171/100000000000000 : ℝ)) b93 b85 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b95 := Box.mul (l:=(244236687911847/100000000000000 : ℝ)) (u:=(244236687911917/100000000000000 : ℝ)) b32 b94 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b96 := Box.sub (l:=(-157652429778261/100000000000000 : ℝ)) (u:=(-78826214889093/50000000000000 : ℝ)) b86 b95 (by norm_num) (by norm_num)
  have b97 := Box.sub (l:=(1376650636057/20000000000000 : ℝ)) (u:=(172081329511/2500000000000 : ℝ)) b96 b36 (by norm_num) (by norm_num)
  exact h.trans (Box.quotient (r:=(10917/100000 : ℝ)) b55 b73 b97 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

theorem constraints : claim0 :=
  check0

end Generated
#print axioms Generated.constraints
