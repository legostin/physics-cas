module

public import PhysicsCAS.EdgeScale
public import PhysicsCAS.EdgeIntervals

/-! Combine physical existence, uniqueness, and certified moment envelopes with general interval decisions. -/
@[expose] public section
noncomputable section
namespace Beam
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 2300000

open Pulse
namespace Edge

open Schedule
variable {n e a d : ℝ}

def vacuumEdge (e : ℝ) := prim (mean tilt e) 1-1
def lightEdge (e a : ℝ) := output ramp e a-1

theorem residual (h : 2≤n) (he : 0<e) (hu : e≤1) (k : d ∈ Icc 0 (maxTune e)) :
    n*(output (shade n) e d-prim (mean (shape n) e) 1)=
      (n-2)*rise e d-2*(vacuumEdge e-lightEdge e d) := by
  rw [mul_sub,meanScale h,fieldScale h he hu k,vacuumEdge,lightEdge]
  ring

theorem fullTest (h : 2≤n) (he : 0<e) (hu : e≤1) :
    (∃! a, Solution n e a) ↔ Reaches true n (vacuumEdge e) (lightEdge e (maxTune e))
      (rise e (maxTune e)) := by
  rw [smoothThreshold h he hu,←(sign h he hu).2]
  have j := residual h he hu ⟨(maxRange e).1.le,le_rfl⟩
  have p : 0<n := by linarith
  simp only [Reaches,Pass,ite_true]
  rw [←sub_pos,←mul_pos_iff_of_pos_left p,j,sub_pos]

theorem capped (h : 2≤n) (he : 0<e) (hu : e≤1) (k : d ∈ Ico 0 (maxTune e)) :
    (∃! a, a≤d ∧ Solution n e a) ↔
      Reaches false n (vacuumEdge e) (lightEdge e d) (rise e d) := by
  have l := Ico_subset_Icc_self k
  have j := residual h he hu l
  have p : 0<n := by linarith
  simp only [Reaches,Pass,Bool.false_eq_true,ite_false]
  rw [←sub_nonneg,←j,mul_nonneg_iff_of_pos_left p,sub_nonneg]
  constructor
  · rintro ⟨a,⟨u,m⟩,_⟩
    rw [←m.equal]
    exact ((separatedGate h).increasing (d:=maxTune e) he
      (fun _ hx => positiveCover h he hu hx)).monotoneOn
      ⟨(negativeImpossible h he hu m.toMatch).le,realCap h he m.toMatch⟩ l u
  intro v
  obtain ⟨a,⟨t,u⟩,m⟩ := root h he hu l v
  have z := regular h he hu ⟨t.le,u.trans_lt k.2⟩
  exact ⟨a,⟨u,m,z,z.realize (separatedGate h) m.equal⟩,fun _ y => unique h he hu y.2.toMatch m⟩

theorem noCap (h : 2≤n) (he : 0<e) (hu : e≤1) (hd : d*(n-1)<low) :
    ¬∃ a, a≤d ∧ Match n e a := by
  rintro ⟨a,u,m⟩
  exact hd.not_ge ((inverse h he hu m).1.trans (mul_le_mul_of_nonneg_right u (by linarith)))

theorem guarantee (h : 2≤n) (he : 0<e) (hu : e≤1)
    (wide : 1+7*(16+e^2)/60<n) (hd : high≤d*(n-1)) :
    ∃! a, a≤d ∧ Solution n e a := by
  obtain ⟨a,⟨_,m⟩,_⟩ := certified h he hu wide
  have v : a≤d := le_of_mul_le_mul_right ((inverse h he hu m.toMatch).2.trans hd)
    (by linarith : 0<n-1)
  exact ⟨a,⟨v,m⟩,fun _ w => unique h he hu w.2.toMatch m.toMatch⟩

theorem capRange (h : 2≤n) (he : 0<e) (hu : e≤1)
    (m : Match n e a) (u : a≤d) :
    a ∈ Icc (low/(n-1)) (min (high/(n-1)) d) :=
  ⟨(location h he hu m).1,le_min (location h he hu m).2 u⟩

def Window (e d : ℝ) (j k : ℕ) :=
  (∀ i : ℕ, 0 < i → (∃ a, a≤d ∧ Match i e a) → j ≤ i) ∧
  (∀ i : ℕ, k ≤ i → ∃! a, a≤d ∧ Solution i e a)

theorem window (he : 0<e) (hu : e≤1) (p : 0<d) (j k : ℕ)
    (l : j=3 ∨ d*((j:ℝ)-2)<low) (r : 3≤k) (v : high≤d*((k:ℝ)-1)) :
    Window e d j k := by
  constructor
  · rintro i t ⟨x,q,m⟩
    have y := (integer he hu i t).1.mp ⟨x,m⟩
    rcases l with rfl|l
    · exact y
    by_contra! u
    have z : (i:ℝ)+1≤(j:ℝ) := by exact_mod_cast (show i+1≤j from u)
    have hi : (3:ℝ) ≤ i := by exact_mod_cast y
    have w : d*((i:ℝ)-1)<low :=
      (mul_le_mul_of_nonneg_left (by linarith : (i:ℝ)-1≤(j:ℝ)-2) p.le).trans_lt l
    exact noCap (by linarith) he hu w ⟨_,q,m⟩
  intro i t
  have f : (3:ℝ) ≤ i := by exact_mod_cast r.trans t
  have g : (k:ℝ) ≤ i := by exact_mod_cast t
  exact guarantee (by linarith) he hu (wideEnough he hu f)
    (v.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right g 1) p.le))

theorem closedBox (h : 2≤n) (he : 0<e) (hu : e≤1) (d : ℝ) :
    ∀ a, a≤d → Match n e a →
      a ∈ Icc (low/(n-1)) (min (high/(n-1)) (min d (1/16))) :=
  fun _ u m => capRange h he hu m (le_min u (ceiling h he m))

theorem ruledOut (h : 2≤n) (he : 0<e) (hu : e≤1) (k : min d (1/16)*(n-1)<low) :
    ¬∃ a, a≤d ∧ Match n e a := by
  rintro ⟨a,v,m⟩
  exact noCap h he hu k ⟨a,le_min v (ceiling h he m),m⟩

/-- Input to the numerical bridge. Membership in this box is a hypothesis,
deliberately kept separate from the analytic theorems and interval decisions. -/
def Measured (e : ℝ) (B : Bounds) := Sample B (vacuumEdge e/e^2)
  (lightEdge e (maxTune e)/e^2) (rise e (maxTune e)/e^2)

theorem fence (he : 0<e) (hu : e≤1) {B : Bounds} (g : Good B)
    (k : Measured e B) : critical e ∈ Icc (easy B) (hard B) := by
  have h := (criticalRange he hu).1.le
  have j := residual h he hu ⟨(maxRange e).1.le,le_rfl⟩
  rw [(atBoundary he hu).1.equal,sub_self,mul_zero] at j
  have a : 2*(vacuumEdge e/e^2-lightEdge e (maxTune e)/e^2)=
      (critical e-2)*(rise e (maxTune e)/e^2) := by
    field_simp
    linarith only [j]
  constructor
  · apply (possible (s:=false) g h).mp
    exact ⟨_,_,_,k,a.le⟩
  by_contra! r
  have bad := (guaranteed (s:=true) g h).mpr r _ _ _ k
  exact a.not_lt bad

theorem aboveFence (he : 0<e) (hu : e≤1) {B : Bounds} (g : Good B)
    (k : Measured e B) (v : hard B<n) : ∃! a, Solution n e a := by
  have y := (fence he hu g k).2.trans_lt v
  exact (smoothThreshold ((criticalRange he hu).1.le.trans y.le) he hu).mpr y

theorem belowFence (he : 0<e) (hu : e≤1) {B : Bounds} (g : Good B)
    (k : Measured e B) (h : 2≤n) (v : n<easy B) : ¬∃ a, Match n e a := by
  rintro ⟨a,p⟩
  have y := (realThreshold h he hu).mp ⟨a,p,fun _ m => unique h he hu m p⟩
  exact (v.trans_le (fence he hu g k).1).not_ge y

end Edge
end Beam
