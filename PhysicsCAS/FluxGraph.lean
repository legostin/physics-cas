module

public import PhysicsCAS.FluxClasses

/-! The fixed-p'₃ period argument, after reduction to edge coefficients.
The geometric reduction, the two generating classes, and the remaining
vertical period are hypotheses of the classification lemma. -/
@[expose] public section
namespace FluxGraph
open FluxClass
set_option maxHeartbeats 1400000

/-- Minors in the order u,v,t,s multiplied by two. -/
structure Two where
  uv : ℤ
  ut : ℤ
  us : ℤ
  vt : ℤ
  vs : ℤ
  ts : ℤ

/-- Twice an integral element plus a wedge with (1,1,1,1). -/
def exterior (p : Two) : Prop := ∃ a b c d : ℤ,
  (p.uv-a+b)%2=0 ∧ (p.ut-a+c)%2=0 ∧ (p.us-a+d)%2=0 ∧
  (p.vt-b+c)%2=0 ∧ (p.vs-b+d)%2=0 ∧ (p.ts-c+d)%2=0

/-- Sum of transported boundaries on two glide loops. -/
def balance (p q : Two) : Prop :=
  -2*p.uv-2*q.uv=0 ∧ -2*q.ut=0 ∧ -2*q.us=0 ∧ -2*p.vt=0 ∧ -2*p.vs=0

theorem parity {p q : Two} (a : exterior p) (b : exterior q) (h : balance p q) :
    p.ut%2=p.uv%2 ∧ p.us%2=p.uv%2 ∧ q.vt%2=p.uv%2 ∧ q.vs%2=p.uv%2 ∧
    p.ts%2=0 ∧ q.ts%2=0 := by
  obtain ⟨i,j,k,l,ha⟩ := a
  obtain ⟨r,s,t,u,hb⟩ := b
  unfold balance at h
  omega

/-- The kernel left after removing all four mixed periods consists
of opposite integral uv coefficients and two integral ts terms. -/
theorem residual {p q : Two} (a : exterior p) (b : exterior q) (h : balance p q)
    (i : p.ut=0) (j : p.us=0) (k : q.vt=0) (l : q.vs=0) :
    ∃ n r t : ℤ, p = ⟨2*n,0,0,0,0,2*r⟩ ∧ q = ⟨-2*n,0,0,0,0,2*t⟩ := by
  have z := parity a b h
  unfold balance at h
  refine ⟨p.uv/2,p.ts/2,q.ts/2,?_⟩
  cases p; cases q
  simp only [Two.mk.injEq] at *
  omega

def minor (p m : ℤ) : Prop := p=4*m ∨ p= -4*m

def recorded (r : Raw) (p q : Two) : Prop :=
  minor r.a p.ut ∧ minor r.b q.vt ∧ minor r.u p.us ∧ minor r.v q.vs

theorem agree {p m : ℤ} (a : minor p m) : p%4=0 ∧ p%8=(4*m)%8 := by
  unfold minor at a
  omega

theorem mixed {p q : Two} {r : Raw} (a : exterior p) (b : exterior q)
    (h : balance p q) (w : recorded r p q) :
    r.a%4=0 ∧ r.b%8=r.a%8 ∧ r.u%8=r.a%8 ∧ r.v%8=r.a%8 := by
  have z := parity a b h
  have g := agree w.1
  have f := agree w.2.1
  have k := agree w.2.2.1
  have l := agree w.2.2.2
  omega

/-- A complete description conditional on three geometric inputs.
Realization gives a test representative with any allowed four periods,
so that the last comparison needs only the pure vertical kernel. -/
theorem classification (realized : Raw → Prop)
    (construct : ∀ p, available p → realized p)
    (edges : ∀ p, realized p → ∃ u v, exterior u ∧ exterior v ∧ balance u v ∧ recorded p u v)
    (vertical : ∀ p q, realized p → realized q → p.a=q.a → p.b=q.b → p.u=q.u → p.v=q.v →
      (p.g-q.g)%8=0) (p : Raw) :
    realized p ↔ available p := by
  refine ⟨fun hp => ?_,construct p⟩
  obtain ⟨u,v,a,b,h,w⟩ := edges p hp
  have g := mixed a b h w
  let q := {p with g:=4-p.a}
  have cq := construct q (by unfold available q; dsimp; omega)
  have z := vertical p q hp cq rfl rfl rfl rfl
  change (p.g-(4-p.a))%8=0 at z
  unfold available
  omega

end FluxGraph
