module

public import PhysicsCAS.BeamZoom

/-! Observations on both sides of a gap: equal positions and velocities in all four coordinates, for the same affine normalization and norm. -/
@[expose] public section
noncomputable section
namespace Beam
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 2300000

open Pulse (State Ray)
open Brinkmann (Geodesic Geometry entry)

def Launchable (p q : ℝ → ℝ) : Prop :=
  ∀ (m d : ℝ) (a b : State), ∃ x y v w,
    Geodesic p q m x y v w ∧ x 0=a ∧ y 0=b ∧ v 0=d ∧ w 0=entry m a b

def SameAt (k E : ℝ → ℝ) (t : ℝ) : Prop :=
  ∀ {m x y v w X Y V W}, Geodesic (-k) k m x y v w →
    Geodesic (intensity E) (intensity E) m X Y V W →
    x 0=X 0 → y 0=Y 0 → v 0=V 0 → x t=X t ∧ y t=Y t ∧ v t=V t ∧ w t=W t

variable {a b t D : ℝ} {p q k E : ℝ → ℝ} {M : Pulse.Mat}

theorem launch (h : Geometry p q E) : Launchable p q := by
  obtain ⟨p0,q0,_⟩ := h.outside 0 (.inl le_rfl)
  intro m d a b
  obtain ⟨x,i,u⟩ := Pulse.existsRay h.left.continuous (by norm_num : (0:ℝ)≤4) a
  obtain ⟨y,j,v⟩ := Pulse.existsRay h.right.continuous (by norm_num : (0:ℝ)≤4) b
  refine ⟨x,y,_,_,Brinkmann.trajectory u v (diff h.left) (diff h.right) m d,i,j,?_,?_⟩
  · unfold Brinkmann.path; ring
  simp [Brinkmann.speed,Brinkmann.rate,p0,q0,i,j,entry]

theorem increment {m x y v w} (g : Geodesic p q m x y v w) (ht : t ∈ Icc 0 4) :
    v t=Brinkmann.path m (v 0) x y t := by
  obtain ⟨l,r,a⟩ := g.rays
  have j (s) (hs : s ∈ Icc (0:ℝ) 4) :
      HasDerivAt (fun u => v u-Brinkmann.path m (v 0) x y u) 0 s := by
    simpa only [a s hs,sub_self] using
      (g.vdot s hs).fun_sub (Brinkmann.clockJet l r m (v 0) hs)
  have f := Pulse.fixed j ht
  rw [show Brinkmann.path m (v 0) x y 0=v 0 by unfold Brinkmann.path; ring,sub_self] at f
  exact sub_eq_zero.mp f

theorem kFlat (m : Twins k E M) : flat k 0 4 := fun t ht => (m.grav.outside t ht).2.1
theorem eFlat (m : Twins k E M) : flat (intensity E) 0 4 :=
  fun t ht => (m.em.outside t ht).1

theorem compressed (h : Gap a b) (m : Twins k E M) (ht : t ∈ Icc 0 4)
    (o : outsideGap a b t) : SameAt (compress a b k) (squeeze a b E) t := by
  intro l x y v w X Y V W g u i j r
  obtain ⟨rx,ry,z⟩ := g.rays
  obtain ⟨rX,rY,Z⟩ := u.rays
  have first : -(compress a b k)=compress a b (-k) := by funext s; simp [compress,neg_div]
  have second : intensity (squeeze a b E)=compress a b (intensity E) := by
    funext s; simp [compress,intensity,squeeze,div_pow]
  rw [first] at rx
  rw [second] at rX rY
  have e := h.same m.first.effect m.third.effect
    (fun s hs => (m.grav.outside s hs).1) (eFlat m) rx rX i ht o
  have f := h.same m.second.effect m.third.effect (kFlat m) (eFlat m) ry rY j ht o
  refine ⟨e,f,?_,?_⟩
  · rw [increment g ht,increment u ht,Brinkmann.path,Brinkmann.path,r,i,j,e,f]
  have L := h.flat (kFlat m) t o
  have R := h.flat (eFlat m) t o
  rw [z _ ht,Z _ ht]
  simp [Brinkmann.speed,Brinkmann.rate,second,e,f,L,R]

structure Hidden (a b D : ℝ) (k E : ℝ → ℝ) : Prop where
  window : Gap a b
  grav : Geometry (-k) k 0
  em : Geometry (intensity E) (intensity E) E
  gravity : ∃ t ∈ Ioo a b, k t≠0
  light : ∃ t ∈ Ioo a b, E t≠0
  small : Light k E D
  flatK : flat k a b
  flatE : flat E a b
  first : NoPair (-k)
  second : NoPair k
  third : NoPair (intensity E)
  left : Launchable (-k) k
  right : Launchable (intensity E) (intensity E)
  same : ∀ t ∈ Icc (0:ℝ) 4, outsideGap a b t → SameAt k E t

end Beam
