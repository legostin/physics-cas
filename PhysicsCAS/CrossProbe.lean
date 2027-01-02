module

public import PhysicsCAS.CrossCartesian
public import PhysicsCAS.CrossBand
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1200000
@[expose] public section
noncomputable section
namespace Cross

variable {K : Type*} [Field K] [CharZero K]

/-! Read the two travelling coefficients and the three entries of the
longitudinal column. A fixed element has the same reading at every
coordinate. This assumption is explicit, as are the frame and wave model. -/

variable {F : Frame K} {Q : Sky K} {i : K}

def Vanish (i : K) (Q : Sky K) :=
  (tensor i Q).z.x = 0 ∧ (tensor i Q).z.y = 0 ∧ (tensor i Q).z.z = 0

theorem vanish_iff (j : i^2= -1) : Vanish i Q ↔ Pure Q := by
  have n : i≠0 := fun e => by rw [e] at j; norm_num at j
  simp only [Vanish,tensor,Pure]
  constructor
  · rintro ⟨a,b,c⟩
    replace a := (mul_eq_zero.mp a).resolve_left (neg_ne_zero.mpr n)
    exact ⟨by linear_combination (a+b)/2,by linear_combination -3*c/2,
      by linear_combination (a-b)/2⟩
  rintro ⟨a,b,c⟩
  simp [a,b,c]

/-- The coordinate is the relevant null parameter for a profile,
and zero for a constant component. The Boolean selects a quadrature. -/
structure Meter (F : Frame K) where
  read : Bool → ℚ → K → ℝ
  zero : ∀ a b, read a b 0 = 0
  constant : ∀ x, Fixed F x → ∀ a b, read a b x = read a 0 x

def channel (i : K) (Q : Sky K) : Channel → K
  | .plus => Q.p
  | .minus => Q.q
  | .xz => (tensor i Q).z.x
  | .yz => (tensor i Q).z.y
  | .zz => (tensor i Q).z.z

def value (M : Meter F) (i : K) (Q : Sky K) (key : Key) : ℝ :=
  M.read key.2.1 key.2.2 (channel i Q key.1)

def Observed (F : Frame K) (i : K) (Q : Sky K) (l : List Band) (d : ℝ) :=
  0≤d ∧ ∃ M : Meter F, ∀ r∈l, Inside d (value M i Q (group .free r)) r

def Restrict (F : Frame K) (i : K) (Q : Sky K) : Cut → Prop
  | .free => True
  | .plus => Fixed F Q.p
  | .minus => Fixed F Q.q
  | .pure => Vanish i Q

variable {l : List Band} {d : ℝ} {c : Cut}

theorem identified (t : Restrict F i Q c) (M : Meter F) (a : Band) :
    value M i Q (group c a) = value M i Q (group .free a) := by
  rcases a with ⟨j,b,s,x,y⟩
  cases c <;> cases j <;> simp [group,value,channel]
  · exact (M.constant Q.p t b s).symm
  exact (M.constant Q.q t b s).symm

theorem fixed_reading (t : Restrict F i Q c) (M : Meter F)
    (j : Key) (h : pinned c j) : value M i Q j=0 := by
  simp only [pinned,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨e,n⟩ := h
  subst c
  rcases j with ⟨x,y,z⟩
  change Vanish i Q at t
  rcases t with ⟨a,b,u⟩
  cases x <;> simp_all only [background,value,channel,M.zero,Bool.false_eq_true]

theorem Observed.lower (o : Observed F i Q l d) (t : Restrict F i Q c) :
    (cost c l : ℝ) ≤ d := by
  obtain ⟨h,M,j⟩ := o
  refine threshold.mp ⟨h,value M i Q,fixed_reading t M,fun a w => ?_⟩
  rw [identified t]
  exact j a w

def movingLimit (l : List Band) := min (cost .plus l) (cost .minus l)
def limit (l : List Band) := min (movingLimit l) (cost .pure l)

theorem Observed.moving (p : Planar F Q) (w : Free F Q)
    (o : Observed F i Q l d) (b : d<(movingLimit l:ℝ)) : Travel F Q := by
  rw [movingLimit,Rat.cast_min,lt_min_iff] at b
  apply (travel_iff F Q).mpr
  refine ⟨p,w,fun e => b.1.not_ge (o.lower (c:=.plus) ?_),
    fun e => b.2.not_ge (o.lower (c:=.minus) ?_)⟩
  · have q := w.vp
    rw [p.rk] at q
    exact (show Fixed F Q.p from ⟨e,by linear_combination -q/2,p.lp,p.rp⟩)
  have q := w.uq
  rw [p.ln] at q
  exact (show Fixed F Q.q from ⟨by linear_combination -q/2,e,p.lq,p.rq⟩)

theorem Observed.forecast (f : Fixed F i) (j : i^2= -1) (p : Planar F Q)
    (w : Free F Q) (o : Observed F i Q l d) (b : d<(movingLimit l:ℝ)) :
    (∀ A s, Maxwell F A → ¬Match Q A A s) ∧
    (Pair F Q ∨ Mixed F Q → Vanish i Q) := by
  have t := o.moving p w b
  refine ⟨fun _ _ => no_single t,fun e => (vanish_iff j).mpr ?_⟩
  rcases e with r|r
  · exact ((pair_iff t f j).mp r).1
  exact ((recognize t).mp r).1

theorem Observed.exclude (f : Fixed F i) (j : i^2= -1) (p : Planar F Q)
    (w : Free F Q) (o : Observed F i Q l d) (b : d<(limit l:ℝ)) :
    ¬Vanish i Q ∧ ¬Mixed F Q ∧ ¬Pair F Q ∧ TwoProducts F Q ∧
    (HasRoots K → Triple F Q) := by
  rw [limit,Rat.cast_min,lt_min_iff] at b
  have e : ¬Vanish i Q := fun z => b.2.not_ge (o.lower (c:=.pure) z)
  have x := (o.forecast f j p w b.1).2
  have t := o.moving p w b.1
  exact ⟨e,fun g => e (x (.inr g)),fun g => e (x (.inl g)),two_products t,three t⟩

end Cross
