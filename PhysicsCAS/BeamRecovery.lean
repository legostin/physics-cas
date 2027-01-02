module

public import PhysicsCAS.BeamWindow

/-! With dense sampling, the positions of two independent launches determine an arbitrary continuous scalar tidal profile on the open slab. -/
@[expose] public section
noncomputable section
namespace Beam
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 2300000

open Pulse (Ray State)
variable {S : Set ℝ} {p q : ℝ → ℝ}

def Room (S : Set ℝ) := ∃ a b, Gap a b ∧ ∀ t ∈ S, outsideGap a b t

def Sampled (S : Set ℝ) (p q : ℝ → ℝ) (a : State) :=
  ∃ x y, Ray p 4 x ∧ Ray q 4 y ∧ x 0=a ∧ y 0=a ∧
    ∀ t ∈ S, t ∈ Icc (0:ℝ) 4 → (x t).1=(y t).1

theorem fill (d : ¬ Room S) {f g : ℝ → ℝ}
    (k : ∀ t ∈ S, t ∈ Icc (0:ℝ) 4 → f t=g t)
    {s : ℝ} (hs : s ∈ Ioo (0:ℝ) 4) (l : ContinuousAt f s) (r : ContinuousAt g s) :
    f s=g s := by
  by_contra ne
  obtain ⟨a,b,h,c⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (show {t | f t≠g t} ∈ 𝓝 s from (l.ne_iff_eventually_ne r).mp ne)
  have i : max 0 a<s := max_lt hs.1 h.1
  have j : s<min 4 b := lt_min hs.2 h.2
  refine d ⟨max 0 a,min 4 b,⟨le_max_left _ _,i.trans j,min_le_left _ _⟩,?_⟩
  intro t ht
  rcases le_or_gt t (max 0 a) with t1|t1
  · exact .inl t1
  rcases le_or_gt (min 4 b) t with t2|t2
  · exact .inr t2
  obtain ⟨l1,l2⟩ := max_lt_iff.mp t1
  obtain ⟨u1,u2⟩ := lt_min_iff.mp t2
  exact (c (show t ∈ Ioo a b from ⟨l2,u2⟩) (k t ht ⟨l1.le,u1.le⟩)).elim

theorem sourceAt (d : ¬ Room S) {x y} (l : Ray p 4 x) (r : Ray q 4 y)
    (k : ∀ t ∈ S, t ∈ Icc (0:ℝ) 4 → (x t).1=(y t).1)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 4) : (p t-q t)*(x t).1=0 := by
  have pos (s) (hs : s ∈ Ioo (0:ℝ) 4) : (x s).1=(y s).1 :=
    fill (f:=fun z => (x z).1) (g:=fun z => (y z).1) d k hs
      (l.pos _ (Ioo_subset_Icc_self hs)).continuousAt (r.pos _ (Ioo_subset_Icc_self hs)).continuousAt
  have vel (s) (hs : s ∈ Ioo (0:ℝ) 4) : (x s).2=(y s).2 := by
    have h := Ioo_subset_Icc_self hs
    exact ((l.pos s h).congr_of_eventuallyEq
      (show (fun z => (y z).1) =ᶠ[𝓝 s] fun z => (x z).1 from
        eventually_of_mem (Ioo_mem_nhds hs.1 hs.2) (fun z hz => (pos z hz).symm))).unique (r.pos s h)
  have h := Ioo_subset_Icc_self ht
  have a := ((l.vel t h).congr_of_eventuallyEq
    (show (fun z => (y z).2) =ᶠ[𝓝 t] fun z => (x z).2 from
      eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) (fun z hz => (vel z hz).symm))).unique (r.vel t h)
  rw [←pos t ht] at a
  linarith

theorem recover (d : ¬ Room S) (h : Sampled S p q (1,0)) (v : Sampled S p q (0,1)) :
    EqOn p q (Ioo (0:ℝ) 4) := by
  obtain ⟨x,X,l,r,i,_,u⟩ := h
  obtain ⟨y,Y,a,b,j,_,k⟩ := v
  intro t ht
  by_contra ne
  have z := (mul_eq_zero.mp (sourceAt d l r u ht)).resolve_left (sub_ne_zero.mpr ne)
  have w := (mul_eq_zero.mp (sourceAt d a b k ht)).resolve_left (sub_ne_zero.mpr ne)
  have f := Pulse.wronskian l a (Ioo_subset_Icc_self ht)
  simp [i,j,Pulse.wr,z,w] at f

def Ambiguous (S : Set ℝ) (D : ℝ) := ∃ k E,
  Brinkmann.Geometry (-k) k 0 ∧ Brinkmann.Geometry (intensity E) (intensity E) E ∧
  (∃ t, k t≠0) ∧ (∃ t, E t≠0) ∧ Light k E D ∧
  Sampled S (-k) (intensity E) (1,0) ∧ Sampled S (-k) (intensity E) (0,1) ∧
  Sampled S k (intensity E) (1,0) ∧ Sampled S k (intensity E) (0,1)

theorem needed {D : ℝ} (h : Ambiguous S D) : Room S := by
  obtain ⟨k,E,grav,_,⟨t,j⟩,_,_,l,m,r,u⟩ := h
  by_contra d
  have ht := within (a:=0) (b:=4) (fun t h => (grav.outside t h).2.1) j
  have eq := (recover d l m ht).trans (recover d r u ht).symm
  rw [Pi.neg_apply] at eq
  exact j (by linarith)

theorem Hidden.samples {a b D : ℝ} {k E : ℝ → ℝ} (h : Hidden a b D k E)
    (o : ∀ t ∈ S, outsideGap a b t) (j : State) :
    Sampled S (-k) (intensity E) j ∧ Sampled S k (intensity E) j := by
  obtain ⟨x,y,v,w,g,i,l,p,_⟩ := h.left 0 0 j j
  obtain ⟨X,Y,V,W,m,r,u,d,_⟩ := h.right 0 0 j j
  have f (s) (hs : s ∈ S) (t : s ∈ Icc (0:ℝ) 4) :=
    h.same s t (o s hs) g m (i.trans r.symm) (l.trans u.symm) (p.trans d.symm)
  exact ⟨⟨x,X,g.rays.1,m.rays.1,i,r,fun t ht k => congrArg Prod.fst (f t ht k).1⟩,
    ⟨y,Y,g.rays.2.1,m.rays.2.1,l,u,fun t ht k => congrArg Prod.fst (f t ht k).2.1⟩⟩

theorem coverage {D : ℝ} (hD : 0<D) : Ambiguous S D ↔ Room S := by
  refine ⟨needed,?_⟩
  rintro ⟨a,b,h,o⟩
  obtain ⟨k,E,t⟩ := h.hide hD
  obtain ⟨s,_,u⟩ := t.gravity
  obtain ⟨r,_,v⟩ := t.light
  obtain ⟨m,z⟩ := t.samples o (1,0)
  obtain ⟨n,y⟩ := t.samples o (0,1)
  exact ⟨k,E,t.grav,t.em,⟨s,u⟩,⟨r,v⟩,t.small,m,n,z,y⟩

end Beam
