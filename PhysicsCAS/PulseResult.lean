module

public import PhysicsCAS.PulseMotion

/-! Smooth vacuum and Einstein–Maxwell pulses with the same full neutral
scattering map between flat cuts. At u=1/2 the two measured tidal
coefficients identify the mixing ratio despite an unknown scale. -/
@[expose] public section
noncomputable section
namespace Brinkmann
open Rosen.Axis Pulse Set
set_option maxHeartbeats 2200000

variable {p q E h : ℝ → ℝ} {r z : ℝ}

def entry (m : ℝ) (a b : State) := (m+a.2^2+b.2^2)/2

structure Mirror (p q : ℝ → ℝ) : Prop where
  existsBeam : ∀ (m c : ℝ) (a b : State),
    ∃ x y v w, Geodesic p q m x y v w ∧ x 0=a ∧ y 0=b ∧ v 0=c ∧ w 0=entry m a b
  exit : ∀ {m x y v w}, Geodesic p q m x y v w →
    x 4=(-(x 0).1,-(x 0).2) ∧ y 4=(-(y 0).1,-(y 0).2) ∧
    v 4=v 0+2*m ∧ w 4=w 0

theorem mirror (g : Geometry p q E) (a : Transfer p 4 flip) (b : Transfer q 4 flip) :
    Mirror p q := by
  obtain ⟨p0,q0,_⟩ := g.outside 0 (Or.inl le_rfl)
  obtain ⟨p4,q4,_⟩ := g.outside 4 (Or.inr le_rfl)
  constructor
  · intro m c l r
    obtain ⟨x,i,h⟩ := existsRay g.left.continuous (by norm_num : (0:ℝ)≤4) l
    obtain ⟨y,j,k⟩ := existsRay g.right.continuous (by norm_num : (0:ℝ)≤4) r
    refine ⟨x,y,_,_,trajectory h k (g.left.differentiable (by simp))
      (g.right.differentiable (by simp)) m c,i,j,?_,?_⟩
    · unfold path; ring
    · simp [speed,rate,p0,q0,i,j,entry]
  intro m x y v w hg
  obtain ⟨rx,ry,wv⟩ := hg.rays
  have l := (a.effect rx).trans (flipRun _)
  have u := (b.effect ry).trans (flipRun _)
  refine ⟨l,u,?_,?_⟩
  · rw [hg.increment,path,l,u]
    simp only [action]
    ring
  · rw [wv 4 (by constructor <;> norm_num),wv 0 (by constructor <;> norm_num)]
    simp [speed,rate,p0,p4,q0,q4,l,u]

structure Match (p q E : ℝ → ℝ) (r z : ℝ) : Prop where
  scaleBound : z ∈ Ioc (0:ℝ) 48
  solution : Geometry p q E
  beam : Mirror p q
  sensor : ∀ x y, R p q (1/2) x y X S X S=z ∧ R p q (1/2) x y Y S Y S=z*r

theorem realize (b : Bump h) (hr : -1≤r) :
    ∃ z, Match (first h r z) (second h r z) (field h r z) r z := by
  obtain ⟨z,A,B,k⟩ := tune b r (c:=0) (by norm_num) (by norm_num)
  obtain ⟨a,c⟩ := k.both b
  have g := train b hr k.size.1
  exact ⟨z,k.size,g,mirror g a c,components b r z⟩

theorem Match.read (m : Match p q E r z) (x y : ℝ) :
    0<R p q (1/2) x y X S X S ∧
    R p q (1/2) x y Y S Y S/R p q (1/2) x y X S X S=r ∧
    ricci p q (1/2) x y S S=z*(1+r) := by
  have hz := m.scaleBound.1
  obtain ⟨a,b⟩ := m.sensor x y
  obtain ⟨u,v⟩ := tide p q (1/2) x y
  rw [a,b,mul_div_cancel_left₀ _ hz.ne',trace,u.symm.trans a,v.symm.trans b]
  exact ⟨hz,rfl,by rw [Rosen.radiation]; ring⟩

theorem Match.matter (m : Match p q E r z) (hr : -1<r) : E (1/2) ≠ 0 := by
  have u := (m.read 0 0).2.2
  rw [m.solution.einstein,source,Rosen.radiation] at u
  have t : 0<1+r := by linarith
  intro h
  rw [h] at u
  linarith [mul_pos m.scaleBound.1 t]

theorem isotropic (h : ℝ → ℝ) (z : ℝ) : first h 1 z=second h 1 z := by
  simp [first,second]

/-- The two extreme profiles differ even by the coordinate-invariant
question of whether Ricci vanishes everywhere. -/
theorem extremes :
    ∃ a b, Match (first plateau (-1) a) (second plateau (-1) a) (field plateau (-1) a) (-1) a ∧
      Match (first plateau 1 b) (second plateau 1 b) (field plateau 1 b) 1 b ∧
      (∀ t, field plateau (-1) a t=0) ∧
      (∀ u x y i j, ricci (first plateau (-1) a) (second plateau (-1) a) u x y i j=0) ∧
      first plateau 1 b=second plateau 1 b ∧ field plateau 1 b (1/2)≠0 ∧
      0<ricci (first plateau 1 b) (second plateau 1 b) (1/2) 0 0 S S := by
  obtain ⟨a,u⟩ := realize smoothPulse (le_refl (-1))
  obtain ⟨b,v⟩ := realize smoothPulse (by norm_num : (-1:ℝ)≤1)
  obtain ⟨z,m⟩ := vacuum smoothPulse a
  refine ⟨a,b,u,v,z,m,isotropic _ _,v.matter (by norm_num),?_⟩
  rw [(v.read 0 0).2.2]
  have := v.scaleBound.1
  positivity

end Brinkmann
