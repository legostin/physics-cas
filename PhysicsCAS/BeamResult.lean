module

public import PhysicsCAS.BeamDisjoint

/-! A pair of smooth sandwich waves with no conjugate cuts and identical full neutral data. The Ricci tensors distinguish them intrinsically. -/
@[expose] public section
noncomputable section
namespace Beam
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 2300000

open Pulse (State Mat)
open Brinkmann (entry action Geodesic Geometry ricci)
open Rosen.Axis

def delay (M : Mat) (m : ℝ) (x y : State) :=
  (m*4+action (M.run x)+action (M.run y)-action x-action y)/2

structure Scattering (p q : ℝ → ℝ) (M : Mat) : Prop where
  allData : ∀ (m d : ℝ) (a b : State), ∃ x y v w,
    Geodesic p q m x y v w ∧ x 0=a ∧ y 0=b ∧ v 0=d ∧ w 0=entry m a b
  exit : ∀ {m x y v w}, Geodesic p q m x y v w →
    x 4=M.run (x 0) ∧ y 4=M.run (y 0) ∧
    v 4=v 0+delay M m (x 0) (y 0) ∧ w 4=entry m (M.run (x 0)) (M.run (y 0))

variable {p q E k : ℝ → ℝ} {M : Mat}
theorem scattering (g : Geometry p q E) (l : Clear p M) (r : Clear q M) :
    Scattering p q M := by
  obtain ⟨p0,q0,_⟩ := g.outside 0 (Or.inl le_rfl)
  obtain ⟨p4,q4,_⟩ := g.outside 4 (Or.inr le_rfl)
  constructor
  · intro m d a b
    obtain ⟨x,i,h⟩ := Pulse.existsRay g.left.continuous (by norm_num : (0:ℝ)≤4) a
    obtain ⟨y,j,t⟩ := Pulse.existsRay g.right.continuous (by norm_num : (0:ℝ)≤4) b
    refine ⟨x,y,_,_,Brinkmann.trajectory h t (diff g.left) (diff g.right) m d,i,j,?_,?_⟩
    · unfold Brinkmann.path; ring
    simp [Brinkmann.speed,Brinkmann.rate,p0,q0,i,j,entry]
  intro m x y v w h
  obtain ⟨rx,ry,s⟩ := h.rays
  have a := l.effect.effect rx
  have b := r.effect.effect ry
  refine ⟨a,b,?_,?_⟩
  · rw [h.increment,Brinkmann.path,a,b]; rfl
  rw [s 4 (by constructor <;> norm_num)]
  simp [Brinkmann.speed,Brinkmann.rate,p4,q4,a,b,entry]

def intensity (E : ℝ → ℝ) := fun u => E u^2

structure Twins (k E : ℝ → ℝ) (M : Mat) : Prop where
  grav : Geometry (-k) k 0
  em : Geometry (intensity E) (intensity E) E
  gravity : ∃ s, k s≠0
  light : ∃ s, E s≠0
  first : Clear (-k) M
  second : Clear k M
  third : Clear (intensity E) M
  left : Scattering (-k) k M
  right : Scattering (intensity E) (intensity E) M

theorem Twins.distinct (h : Twins k E M) :
    (∀ t x y i j, ricci (-k) k t x y i j=0) ∧
    (∃ t ∈ Ioo (0:ℝ) 4, 0<ricci (intensity E) (intensity E) t 0 0 S S) ∧
    (∃ t ∈ Ioo (0:ℝ) 4, Brinkmann.R (-k) k t 0 0 Y S Y S≠0) := by
  refine ⟨?_,?_,?_⟩
  · intro t x y i j
    rw [Brinkmann.trace]
    cases i <;> cases j <;> simp [Rosen.radiation]
  · obtain ⟨t,j⟩ := h.light
    have z : t ∈ Ioo (0:ℝ) 4 := by
      by_contra r
      rw [mem_Ioo,not_and_or] at r
      exact j (h.em.outside t (by rcases r with r|r <;> [left;right] <;> linarith)).2.2
    refine ⟨t,z,?_⟩
    rw [Brinkmann.trace,Rosen.radiation,intensity]
    exact add_pos (sq_pos_of_ne_zero j) (sq_pos_of_ne_zero j)
  obtain ⟨t,j⟩ := h.gravity
  exact ⟨t,by
    by_contra r
    rw [mem_Ioo,not_and_or] at r
    exact j (h.grav.outside t (by rcases r with r|r <;> [left;right] <;> linarith)).2.1,
    by rw [(Brinkmann.tide (-k) k t 0 0).2]; exact j⟩

theorem geometry (l : ContDiff ℝ ∞ p) (r : ContDiff ℝ ∞ q) (j : ContDiff ℝ ∞ E)
    (e : ∀ t, p t+q t=2*E t^2)
    (m : ∀ t : ℝ, t≤0 ∨ 4≤t → p t=0 ∧ q t=0 ∧ E t=0) :
    Geometry p q E :=
  ⟨l,r,j,fun _ _ _ => Brinkmann.symmetric _ _ _,Brinkmann.compatible (diff l) (diff r),
    Brinkmann.closed _,Brinkmann.free _ _ _,fun t x y i j => by
      rw [Brinkmann.trace,e,Brinkmann.source],m⟩

variable {m c : ℝ} {w b v : ℝ → ℝ} {u : ℝ ≃o ℝ}

theorem pairs (h : Gauge w b v c u) (a : Triple w k E m) :
    Twins (tide b c u k) (wave b c u E) (matrix (b 1) (v 1) c m) := by
  have r := h.tideSmooth a.ks
  have s := h.waveSmooth a.es
  have t : ContDiff ℝ ∞ (intensity (wave b c u E)) := s.pow 2
  have g : Geometry (-(tide b c u k)) (tide b c u k) 0 := by
    refine geometry r.neg r contDiff_const (fun t => by simp) ?_
    intro t ht
    simp [tide,a.localized.1 _ (h.time.out ht)]
  have f : Geometry (intensity (wave b c u E)) (intensity (wave b c u E)) (wave b c u E) := by
    refine geometry t t s (fun t => by unfold intensity; ring) ?_
    intro t ht
    simp [intensity,wave,a.localized.2 _ (h.time.out ht)]
  obtain ⟨r1,y1⟩ := a.first
  obtain ⟨r2,y2⟩ := a.second
  obtain ⟨r3,y3⟩ := a.isotropic
  have l := h.clear y1 a.ks.neg
  have d := h.clear y2 a.ks
  have i := h.clear y3 (a.es.pow 2)
  rw [show tide b c u (fun t => -k t)= -tide b c u k by funext t; simp [tide]] at l
  rw [show tide b c u (fun t => E t^2)=intensity (wave b c u E) by
    funext t; simp [tide,intensity,wave,mul_pow]] at i
  refine ⟨g,f,?_,?_,l,d,i,scattering g l d,scattering f i i⟩
  · obtain ⟨t,j⟩ := a.gravity
    refine ⟨u t,?_⟩
    simp only [tide,OrderIso.symm_apply_apply]
    exact mul_ne_zero (pow_ne_zero 2 (div_ne_zero (pow_ne_zero 2 (h.pos t).ne') h.time.pos.ne')) j
  obtain ⟨t,j⟩ := a.light
  refine ⟨u t,?_⟩
  simp only [wave,OrderIso.symm_apply_apply]
  exact mul_ne_zero (div_ne_zero (pow_ne_zero 2 (h.pos t).ne') h.time.pos.ne') j

end Beam
