module

public import PhysicsCAS.EdgeLine
public import PhysicsCAS.EdgeActive
public import PhysicsCAS.BeamWeak

/-! An explicit critical rate. Equality permits pointwise real fields. Smooth realization follows on the strict side. -/
@[expose] public section
noncomputable section
namespace Beam
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 2300000

open Pulse
namespace Edge

variable {n e a d : ℝ}

/-- The strict class includes actual smooth Einstein–Maxwell fields. -/
structure Solution (n e a : ℝ) : Prop extends Match n e a where
  openRoot : Regular n e a (shade n)
  geometry : ∃ k E M, Realized n e a (shape n) (shade n) k E M

theorem unique (h : 2≤n) (he : 0<e) (hu : e≤1) {b : ℝ}
    (u : Match n e a) (v : Match n e b) : a=b := by
  have k := (separatedGate h).increasing he
    (d:=maxTune e) (fun _ hx => positiveCover h he hu hx)
  apply k.injOn _ _ (u.equal.trans v.equal.symm)
  · exact ⟨(negativeImpossible h he hu u).le,realCap h he u⟩
  exact ⟨(negativeImpossible h he hu v).le,realCap h he v⟩

theorem root (h : 2≤n) (he : 0<e) (hu : e≤1) (hd : d ∈ Icc 0 (maxTune e))
    (v : prim (mean (shape n) e) 1≤output (shade n) e d) :
    ∃ a ∈ Ioc (0:ℝ) d, Match n e a := by
  have g := separatedGate h
  have c := g.outputCont (d:=d)
    (fun _ hx => positiveCover h he hu ⟨hx.1,hx.2.trans hd.2⟩)
  have k : output (shade n) e 0<prim (mean (shape n) e) 1 := by
    rw [outputZero]
    exact g.gain he
  obtain ⟨a,y,r⟩ := intermediate_value_Icc hd.1 c ⟨k.le,v⟩
  have p : 0<a := y.1.lt_of_ne (by rintro rfl; exact k.ne r)
  exact ⟨a,⟨p,y.2⟩,existsField h he hu ⟨p.le,y.2.trans hd.2⟩ r⟩

theorem strictRoot (h : 2≤n) (he : 0<e) (hu : e≤1) (hd : d ∈ Icc 0 (maxTune e))
    (v : prim (mean (shape n) e) 1<output (shade n) e d) :
    ∃ a ∈ Ioo (0:ℝ) d, Solution n e a := by
  obtain ⟨a,⟨p,q⟩,m⟩ := root h he hu hd v.le
  have j : a<d := q.lt_of_ne (by rintro rfl; exact v.ne m.equal.symm)
  have l := regular h he hu ⟨p.le,j.trans_le hd.2⟩
  exact ⟨a,⟨p,j⟩,m,l,l.realize (separatedGate h) m.equal⟩

theorem realThreshold (h : 2≤n) (he : 0<e) (hu : e≤1) :
    (∃! a, Match n e a) ↔ critical e≤n := by
  have k : maxTune e ∈ Icc 0 (maxTune e) := ⟨(maxRange e).1.le,le_rfl⟩
  rw [←(sign h he hu).1]
  constructor
  · rintro ⟨a,m,_⟩
    rw [←m.equal]
    exact ((separatedGate h).increasing (d:=maxTune e) he (fun _ hx => positiveCover h he hu hx)).monotoneOn
      ⟨(negativeImpossible h he hu m).le,realCap h he m⟩ k (realCap h he m)
  intro v
  obtain ⟨a,_,m⟩ := root h he hu k v
  exact ⟨a,m,fun _ z => unique h he hu z m⟩

theorem smoothThreshold (h : 2≤n) (he : 0<e) (hu : e≤1) :
    (∃! a, Solution n e a) ↔ critical e<n := by
  have k : maxTune e ∈ Icc 0 (maxTune e) := ⟨(maxRange e).1.le,le_rfl⟩
  rw [←(sign h he hu).2]
  constructor
  · rintro ⟨a,m,_⟩
    rw [←m.equal]
    exact ((separatedGate h).increasing (d:=maxTune e) he (fun _ hx => positiveCover h he hu hx))
      ⟨(negativeImpossible h he hu m.toMatch).le,realCap h he m.toMatch⟩ k
      (regularBound h m.openRoot)
  intro v
  obtain ⟨a,_,m⟩ := strictRoot h he hu k v
  exact ⟨a,m,fun _ z => unique h he hu z.toMatch m.toMatch⟩

end Edge
end Beam
