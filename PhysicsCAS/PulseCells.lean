module

public import PhysicsCAS.PulseTransfer
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Use a smooth pulse supported in the unit interval and a translated
copy of the same pulse. The order is reversed along the other axis.
The product transfer matrices have equal trace even when they differ. -/
@[expose] public section
noncomputable section
namespace Pulse
open Set Real
open scoped ContDiff
set_option maxHeartbeats 2100000

def Within (h : ℝ → ℝ) : Prop := ∀ u, u≤0 ∨ 1≤u → h u=0

structure Bump (h : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ h
  loc : Within h
  top : ∀ u ∈ Icc (1/4:ℝ) (3/4), h u=1

def plateau (u : ℝ) := smoothTransition (4*u)*smoothTransition (4*(1-u))

theorem smoothPulse : Bump plateau := by
  refine ⟨?_,?_,?_⟩
  · unfold plateau
    fun_prop
  · intro u hu
    unfold plateau
    rcases hu with h|h
    · rw [smoothTransition.zero_of_nonpos (by linarith : 4*u≤0),zero_mul]
    · rw [smoothTransition.zero_of_nonpos (by linarith : 4*(1-u)≤0),mul_zero]
  · intro u hu
    unfold plateau
    rw [smoothTransition.one_of_one_le (by linarith [hu.1] : 1≤4*u),
        smoothTransition.one_of_one_le (by linarith [hu.2] : 1≤4*(1-u)),one_mul]

def block (f g : ℝ → ℝ) (u : ℝ) := f u+g (u-1)+f (u-2)+g (u-3)

variable {f g h : ℝ → ℝ} {A B : Mat}

theorem flat (a : Within f) (b : Within g) (t : ℝ) (ht : t≤0 ∨ 4≤t) :
    block f g t=0 := by
  unfold block
  rcases ht with k|k
  · rw [a t (.inl k),b (t-1) (.inl (by linarith)),a (t-2) (.inl (by linarith)),
        b (t-3) (.inl (by linarith))]; norm_num
  · rw [a t (.inr (by linarith)),b (t-1) (.inr (by linarith)),
        a (t-2) (.inr (by linarith)),b (t-3) (.inr (by linarith))]; norm_num

theorem cell0 (a : Within f) (b : Within g) (t : ℝ) (ht : t ∈ Icc 0 1) :
    block f g t=f t := by
  unfold block
  rw [b (t-1) (.inl (by linarith [ht.2])),a (t-2) (.inl (by linarith [ht.2])),
      b (t-3) (.inl (by linarith [ht.2]))]; ring

theorem cell1 (a : Within f) (b : Within g) (t : ℝ) (ht : t ∈ Icc 0 1) :
    block f g (1+t)=g t := by
  unfold block
  rw [a (1+t) (.inr (by linarith [ht.1])),a (1+t-2) (.inl (by linarith [ht.2])),
      b (1+t-3) (.inl (by linarith [ht.2])),show 1+t-1=t by ring]; ring

theorem period (a : Within f) (b : Within g) (t : ℝ) (ht : t ∈ Icc 0 2) :
    block f g (2+t)=block f g t := by
  unfold block
  rw [a (2+t) (.inr (by linarith [ht.1])),b (2+t-1) (.inr (by linarith [ht.1])),
      a (t-2) (.inl (by linarith [ht.2])),b (t-3) (.inl (by linarith [ht.2])),
      show 2+t-2=t by ring,show 2+t-3=t-1 by ring]; ring

theorem paired (a : Within f) (b : Within g) (l : Transfer f 1 A) (r : Transfer g 1 B) :
    Transfer (block f g) 2 (B.mul A) := by
  have eq := l.join r zero_le_one zero_le_one (cell0 a b) (cell1 a b)
  rwa [one_add_one_eq_two] at eq

theorem twice (a : Within f) (b : Within g) (l : Transfer (block f g) 2 A) :
    Transfer (block f g) 4 (A.mul A) := by
  have eq := l.join l (by norm_num) (by norm_num) (fun _ _ => rfl) (period a b)
  rwa [show (2:ℝ)+2=4 by norm_num] at eq

def part (h : ℝ → ℝ) (a t : ℝ) := a*(h t)^2
def first (h : ℝ → ℝ) (r z : ℝ) := block (part h z) (part h (z*r))
def second (h : ℝ → ℝ) (r z : ℝ) := block (part h (z*r)) (part h z)

theorem Bump.piece (b : Bump h) (z : ℝ) : Within (part h z) := by
  intro u hu
  simp [part,b.loc u hu]

theorem Bump.reg (b : Bump h) (r z : ℝ) :
    ContDiff ℝ ∞ (first h r z) ∧ ContDiff ℝ ∞ (second h r z) := by
  have := b.smooth
  unfold first second block part
  constructor <;> fun_prop

theorem Bump.center (b : Bump h) (r z : ℝ) {t : ℝ} (ht : t ∈ Icc (1/4:ℝ) (3/4)) :
    first h r z t=z ∧ second h r z t=z*r := by
  have u : t ∈ Icc (0:ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  unfold first second
  rw [cell0 (b.piece _) (b.piece _) t u,cell0 (b.piece _) (b.piece _) t u]
  simp [part,b.top t ht]

structure Pair (h : ℝ → ℝ) (r z trace : ℝ) (A B : Mat) : Prop where
  size : z ∈ Ioc (0:ℝ) 48
  one : Transfer (part h z) 1 A
  two : Transfer (part h (z*r)) 1 B
  value : (B.mul A).tr=trace

theorem tune (b : Bump h) (r : ℝ) {c : ℝ} (cl : -2≤c) (cr : c<2) :
    ∃ z A B, Pair h r z c A B := by
  have e := (b.reg r 1).1.continuous
  obtain ⟨z,l,u,M,d,t⟩ := shoot (T:=2) e (show 0<(1/4:ℝ) by norm_num) (b:=3/4)
    (by norm_num) (by norm_num) zero_lt_one
    (fun _ ha => (b.center _ _ ha).1.ge) cl cr
  norm_num at u
  have eq : scale (first h r 1) z=first h r z := by
    funext s
    simp only [scale,first,block,part]
    ring
  rw [eq] at d
  have ch := b.smooth.continuous
  obtain ⟨A,a⟩ := transfer (p:=part h z) (by unfold part; fun_prop) zero_le_one
  obtain ⟨B,w⟩ := transfer (p:=part h (z*r)) (by unfold part; fun_prop) zero_le_one
  have k := d.unique (paired (b.piece z) (b.piece (z*r)) a w)
    (b.reg r z).1.continuous (by norm_num)
  exact ⟨z,A,B,⟨⟨l,u⟩,a,w,k ▸ t⟩⟩

end Pulse
