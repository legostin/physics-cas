module

public import PhysicsCAS.CopyTensor
public import PhysicsCAS.CurvatureProbe

/-! A test on a winding signal. The targeting time depends only on the
phase of the proposed coefficient, and not on its positive magnitude. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
@[expose] public section
noncomputable section
namespace CopyBound

open CurvatureProbe Set

def electric (z : Vector3) := energy (fun i => (z i).re)
def magnetic (z : Vector3) := energy (fun i => (z i).im)
def crossTerm (z : Vector3) := mixed (fun i => (z i).re) (fun i => (z i).im)

/-- Coefficient w*g², with a fixed unit phase w. This allows arbitrary changes
of magnitude, even at each individual probe. -/
def predicts (w : ℂ) (g : ℝ) (z : Vector3) := w * (↑g * dot z)^2

def within (r : ℝ) (target candidate : ℂ) :=
  ‖candidate - target‖^2 ≤ budget r * ‖target‖^2

def target (w : ℂ) (s : ℝ) := -(w*↑(s^2))

variable {w : ℂ} {a s r g : ℝ} {z : Vector3} {f : ℝ → ℂ}

theorem scalar (hw : ‖w‖=1) (s r g : ℝ) (z : Vector3) :
    within r (target w s) (predicts w g z) ↔
      loss s (g*electric z - g*magnetic z) (2*(g*crossTerm z)) ≤ budget r*s^4 := by
  have e : (g:ℂ)*dot z = field (g*electric z) (g*magnetic z) (g*crossTerm z) := by
    rw [split]
    apply Complex.ext <;> simp [field,electric,magnetic,crossTerm] <;> ring
  rw [within,predicts,target,sub_neg_eq_add,←mul_add,e,norm_mul,hw,one_mul,loss_norm,
    norm_neg,norm_mul,hw,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg s)]
  rw [show (s^2)^2 = s^4 by ring]

theorem fields (hw : ‖w‖=1) (hs : 0<s) (hr : 0≤r) (one : r≤1) (hg : 0≤g)
    (h : within r (target w s) (predicts w g z)) :
    floorAt r*s ≤ g*electric z ∧ floorAt r*s ≤ g*magnetic z := by
  have q : Gram (electric z) (magnetic z) (crossTerm z) :=
    gram (fun i => (z i).re) (fun i => (z i).im)
  apply both _ hs hr one ((scalar hw s r g z).mp h)
  refine ⟨mul_nonneg hg q.left,mul_nonneg hg q.right,?_⟩
  rw [mul_pow]
  exact (mul_le_mul_of_nonneg_left q.cs (sq_nonneg g)).trans_eq (by ring)

/-- A direct consequence of the exact level trigger. -/
def Hits (f : ℝ → ℂ) (a : ℝ) (w : ℂ) :=
  ∀ b B : ℝ, b<0 → ∃ t ∈ Ioo (max a b) 0, ∃ s : ℝ, 0<s ∧
    f t=target w s ∧ B<t^2*s^2

theorem from_trigger (hw : ‖w‖=1) (h : Trigger (turn (w*Complex.I) f) a) :
    Hits f a w := by
  intro b B neg
  obtain ⟨t,ht,late,re,hi,large⟩ := h 0 (max B 1) b neg
  let y := (turn (w*Complex.I) f t).im
  have pos : 0<y := (lt_max_of_lt_right zero_lt_one).trans hi
  refine ⟨t,⟨max_lt ht.1 late,ht.2⟩,√y,Real.sqrt_pos.mpr pos,?_,?_⟩
  · have angle : turn (w*Complex.I) f t=Complex.I*↑y := by
      apply Complex.ext <;> simp [re,y]
    have nw : w≠0 := fun p => by simp [p] at hw
    have eq := congrArg (fun z => w*Complex.I*z) angle
    simp only [turn,←mul_assoc,mul_inv_cancel₀ (mul_ne_zero nw Complex.I_ne_zero),one_mul] at eq
    rw [eq,target,Real.sq_sqrt pos.le]
    simp [mul_assoc]
  rw [Real.sq_sqrt pos.le]
  exact (le_max_left _ _).trans_lt large

def Bursts (f : ℝ → ℂ) (a : ℝ) (w : ℂ) (r : ℝ) :=
  ∀ b B : ℝ, b<0 → ∃ t ∈ Ioo (max a b) 0, ∀ g : ℝ, 0≤g → ∀ z : Vector3,
    within r (f t) (predicts w g z) →
    B < t^2*(g*electric z)^2 ∧ B < t^2*(g*magnetic z)^2

theorem bursts (hw : ‖w‖=1) (hit : Hits f a w) (hr : 0<r) (one : r≤1) :
    Bursts f a w r := by
  intro b B neg
  have p : 0<floorAt r := by unfold floorAt; positivity
  obtain ⟨t,ht,s,hs,eq,big⟩ := hit b (B/(floorAt r)^2) neg
  refine ⟨t,ht,fun g hg z fit => ?_⟩
  rw [eq] at fit
  have q := fields hw hs hr.le one hg fit
  have take (x : ℝ) (l : floorAt r*s ≤ x) : B < t^2*x^2 := by
    calc
      B < (t^2*s^2)*floorAt r^2 := (div_lt_iff₀ (by positivity)).mp big
      _ = t^2 * (floorAt r*s)^2 := by ring
      _ ≤ t^2*x^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_pos p hs).le l _) (sq_nonneg _)
  exact ⟨take _ q.1,take _ q.2⟩

end CopyBound
