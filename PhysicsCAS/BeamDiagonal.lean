module

public import PhysicsCAS.BeamRecovery

/-! A single diagonal launch and one scalar readout X−Y suffice for the pure alternatives with fixed axes. This test distinguishes the source class, without recovering both profiles. -/
@[expose] public section
noncomputable section
namespace Beam
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 2300000

open Pulse (Ray State)
open Brinkmann (Geodesic Geometry)

variable {S : Set ℝ} {k E p : ℝ → ℝ} {D a b : ℝ}

theorem sameRay {x y} (r : Continuous p) (l : Ray p 4 x) (m : Ray p 4 y)
    (i : x 0=y 0) {t} (ht : t ∈ Icc (0:ℝ) 4) : x t=y t := by
  have h {x : ℝ → State} (u : Ray p 4 x) : Ray p t x :=
    ⟨fun s hs => u.pos s ⟨hs.1,hs.2.trans ht.2⟩,fun s hs => u.vel s ⟨hs.1,hs.2.trans ht.2⟩⟩
  obtain ⟨A,v⟩ := Pulse.transfer r ht.1
  rw [v.effect (h l),v.effect (h m),i]

/-- In an isotropic wave, every launch with equal transverse initial
states stays on the diagonal. -/
theorem isotropic (h : Geometry p p E) {m x y v w} (r : Geodesic p p m x y v w)
    (i : x 0=y 0) {t} (ht : t ∈ Icc (0:ℝ) 4) : (x t).1-(y t).1=0 := by
  rw [sameRay h.left.continuous r.rays.1 r.rays.2.1 i ht,sub_self]

def Quiet (S : Set ℝ) (k : ℝ → ℝ) := ∃ x y v w,
  Geodesic (-k) k 0 x y v w ∧ x 0=(1,0) ∧ y 0=(1,0) ∧
    ∀ t ∈ S, t ∈ Icc (0:ℝ) 4 → (x t).1-(y t).1=0

theorem single (d : ¬ Room S) (f : flat k 0 4) (q : Quiet S k) : ∀ t, k t=0 := by
  obtain ⟨x,y,v,w,h,i,_,z⟩ := q
  obtain ⟨l,r,_⟩ := h.rays
  have m (s : ℝ) : k s*(x s).1=0 := by
    by_cases a : k s=0
    · rw [a,zero_mul]
    have j := sourceAt d l r (fun t ht hs => sub_eq_zero.mp (z t ht hs)) (within f a)
    rw [Pi.neg_apply] at j
    linarith
  have vx (s) (hs : s ∈ Icc (0:ℝ) 4) : HasDerivAt (fun t => (x t).2) 0 s := by
    simpa only [Pi.neg_apply,neg_neg,m s] using l.vel s hs
  have px (s) (hs : s ∈ Icc (0:ℝ) 4) : HasDerivAt (fun t => (x t).1) 0 s := by
    have j := Pulse.fixed vx hs
    rw [i] at j
    simpa only [j] using l.pos s hs
  intro t
  by_contra ne
  have e := Pulse.fixed px (Ioo_subset_Icc_self (within f ne))
  have u := m t
  rw [e,i] at u
  exact ne (by simpa using u)

theorem Hidden.quiet (h : Hidden a b D k E) (o : ∀ t ∈ S, outsideGap a b t) :
    Quiet S k := by
  obtain ⟨x,y,v,w,r,i,j,l,_⟩ := h.left 0 0 (1,0) (1,0)
  obtain ⟨X,Y,V,W,q,p,u,f,_⟩ := h.right 0 0 (1,0) (1,0)
  refine ⟨x,y,v,w,r,i,j,?_⟩
  intro t ht hs
  obtain ⟨e,g,_⟩ := h.same t hs (o t ht) r q (i.trans p.symm) (j.trans u.symm) (l.trans f.symm)
  rw [e,g]
  exact isotropic h.em q (p.trans u.symm) hs

theorem diagonal (hD : 0<D) :
    (∃ k, Brinkmann.Geometry (-k) k 0 ∧ (∃ t, k t≠0) ∧ (∀ t, |k t|<D) ∧ Quiet S k) ↔ Room S := by
  constructor
  · rintro ⟨k,g,⟨s,o⟩,_,v⟩
    by_contra d
    exact o (single d (fun t l => (g.outside t l).2.1) v s)
  rintro ⟨l,r,h,o⟩
  obtain ⟨k,E,q⟩ := h.hide hD
  obtain ⟨s,_,i⟩ := q.gravity
  exact ⟨k,q.grav,⟨s,i⟩,fun t => (q.small t).1,q.quiet o⟩

end Beam
