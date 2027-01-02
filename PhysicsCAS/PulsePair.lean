module

public import PhysicsCAS.PulseCells

/-! Matching the complete two-axis transfer. On the four-cell train
the two amplitudes always add up to twice the square of a smooth field.
At a zero of the two-cell trace both final maps are minus identity. -/
@[expose] public section
noncomputable section
namespace Pulse
open Set Real
open scoped ContDiff
set_option maxHeartbeats 2100000

def field (h : ℝ → ℝ) (r z t : ℝ) := √(z*(1+r)/2)*block h h t

def flip : Mat := ⟨-1,0,0,-1⟩

theorem flipRun (v : State) : flip.run v=(-v.1,-v.2) := by
  simp [Mat.run,flip]

theorem flipSquare {A : Mat} (hd : A.det=1) (ht : A.tr=0) : A.mul A=flip := by
  unfold Mat.tr at ht
  unfold Mat.det at hd
  apply Mat.ext <;> simp only [Mat.mul,flip]
  · linear_combination A.a*ht-hd
  · linear_combination A.b*ht
  · linear_combination A.c*ht
  · linear_combination A.d*ht-hd

variable {h : ℝ → ℝ} {r z : ℝ} {A B : Mat}

theorem swap (b : Bump h) (r z t : ℝ) (ht : t ∈ Icc 0 1) :
    first h r z (1+t)=second h r z t ∧ second h r z (1+t)=first h r z t ∧
    block h h (1+t)=block h h t := by
  simp only [first,second,cell1 (b.piece _) (b.piece _) t ht,
    cell0 (b.piece _) (b.piece _) t ht,cell1 b.loc b.loc t ht,cell0 b.loc b.loc t ht,and_self]

theorem power (b : Bump h) (r z t : ℝ) :
    first h r z t+second h r z t=z*(1+r)*(block h h t)^2 := by
  let P := fun u => first h r z u+second h r z u=z*(1+r)*(block h h u)^2
  have base (u) (hu : u ∈ Icc 0 1) : P u := by
    unfold P first second
    rw [cell0 (b.piece _) (b.piece _) _ hu,cell0 (b.piece _) (b.piece _) _ hu,
      cell0 b.loc b.loc _ hu]
    unfold part
    ring
  have two (u) (hu : u ∈ Icc 0 2) : P u := by
    rcases le_total u 1 with l|l
    · exact base u ⟨hu.1,l⟩
    have ht : u-1 ∈ Icc (0:ℝ) 1 := ⟨by linarith,by linarith [hu.2]⟩
    obtain ⟨a,c,d⟩ := swap b r z (u-1) ht
    rw [show 1+(u-1)=u by ring] at a c d
    unfold P
    rw [a,c,d,add_comm]
    exact base _ ht
  by_cases out : t≤0 ∨ 4≤t
  · unfold first second
    rw [flat (b.piece _) (b.piece _) t out,flat (b.piece _) (b.piece _) t out,
        flat b.loc b.loc t out]
    ring
  push Not at out
  rcases le_total t 2 with l|l
  · exact two t ⟨out.1.le,l⟩
  have u : t-2 ∈ Icc (0:ℝ) 2 := ⟨by linarith,by linarith [out.2]⟩
  conv_lhs => rw [←show 2+(t-2)=t by ring]
  conv_rhs => rw [←show 2+(t-2)=t by ring]
  unfold first second
  rw [period (b.piece _) (b.piece _) _ u,period (b.piece _) (b.piece _) _ u,period b.loc b.loc _ u]
  exact two _ u

theorem balance (b : Bump h) (hr : -1≤r) (hz : 0<z) (t : ℝ) :
    first h r z t+second h r z t=2*field h r z t^2 := by
  have : 0≤1+r := by linarith
  rw [power b,field,mul_pow,sq_sqrt (by positivity)]
  ring

theorem fieldSmooth (b : Bump h) (r z : ℝ) : ContDiff ℝ ∞ (field h r z) := by
  have := b.smooth
  unfold field block
  fun_prop

theorem exterior (b : Bump h) (r z t : ℝ) (ht : t≤0 ∨ 4≤t) :
    first h r z t=0 ∧ second h r z t=0 ∧ field h r z t=0 := by
  exact ⟨flat (b.piece _) (b.piece _) t ht,flat (b.piece _) (b.piece _) t ht,
    by rw [field,flat b.loc b.loc t ht,mul_zero]⟩

theorem Pair.both (e : Pair h r z 0 A B) (b : Bump h) :
    Transfer (first h r z) 4 flip ∧ Transfer (second h r z) 4 flip := by
  have a := b.piece z
  have g := b.piece (z*r)
  have i := paired a g e.one e.two
  have j := paired g a e.two e.one
  exact ⟨flipSquare i.det e.value ▸ twice a g i,
    flipSquare j.det ((Mat.cyclic _ _).trans e.value) ▸ twice g a j⟩

end Pulse
