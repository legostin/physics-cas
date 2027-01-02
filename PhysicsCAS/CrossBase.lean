module

public import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1200000
@[expose] public section
noncomputable section
namespace Cross

variable {K : Type*} [Field K] [CharZero K]

/-! Plane spin two fields and Maxwell factors.
The derivations u,v are the null directions. l,r are the two complex
transverse derivatives. Only the curvature must inherit planar symmetry. -/

abbrev Op (K : Type*) [Field K] [CharZero K] := Derivation ℤ K K

structure Frame (K : Type*) [Field K] [CharZero K] where
  u : Op K
  v : Op K
  l : Op K
  r : Op K
  uv : Function.Commute u v
  ul : Function.Commute u l
  ur : Function.Commute u r
  vl : Function.Commute v l
  vr : Function.Commute v r
  lr : Function.Commute l r

/-- Coefficients of a X² + 2 b X Y + c Y². -/
structure Ray (K : Type*) where
  a : K
  b : K
  c : K

/-- Coefficients of p X⁴ + 2 k X³ Y + m X² Y² + 2 n X Y³ + q Y⁴. -/
structure Sky (K : Type*) where
  p : K
  k : K
  m : K
  n : K
  q : K

variable (F : Frame K) (Q : Sky K) (A B : Ray K) (s : K)

structure Fixed : Prop where
  u : F.u s = 0
  v : F.v s = 0
  l : F.l s = 0
  r : F.r s = 0

structure Travel : Prop where
  moves : F.u Q.p ≠ 0
  other : F.v Q.q ≠ 0
  vp : F.v Q.p = 0
  uq : F.u Q.q = 0
  lp : F.l Q.p = 0
  rp : F.r Q.p = 0
  lq : F.l Q.q = 0
  rq : F.r Q.q = 0
  k : Fixed F Q.k
  m : Fixed F Q.m
  n : Fixed F Q.n

structure Maxwell : Prop where
  first : F.l A.a = F.u A.b
  second : F.l A.b = F.u A.c
  third : F.r A.c = F.v A.b
  fourth : F.r A.b = F.v A.a

def Wave := F.u (F.v s) = F.l (F.r s)

def product : Sky K :=
  ⟨A.a*B.a,A.a*B.b+A.b*B.a,A.a*B.c+4*A.b*B.b+A.c*B.a,
    A.b*B.c+A.c*B.b,A.c*B.c⟩

/-- One mixed product. The scalar is unrestricted apart from nonvanishing. -/
structure Match : Prop where
  nz : s ≠ 0
  p : A.a*B.a = s*Q.p
  k : A.a*B.b+A.b*B.a = s*Q.k
  m : A.a*B.c+4*A.b*B.b+A.c*B.a = s*Q.m
  n : A.b*B.c+A.c*B.b = s*Q.n
  q : A.c*B.c = s*Q.q

def Pure := Q.k = 0 ∧ Q.m = 0 ∧ Q.n = 0

def RightMoving := F.v s = 0 ∧ F.l s = 0 ∧ F.r s = 0
def LeftMoving := F.u s = 0 ∧ F.l s = 0 ∧ F.r s = 0

variable {F Q A B s}

theorem nonzero {D : Op K} {a : K} (h : D a ≠ 0) : a ≠ 0 :=
  fun e => h (by rw [e,map_zero])

theorem Travel.p (h : Travel F Q) : Q.p ≠ 0 := nonzero h.moves
theorem Travel.q (h : Travel F Q) : Q.q ≠ 0 := nonzero h.other

theorem Match.ray (h : Travel F Q) (g : Match Q A B s) :
    A.a ≠ 0 ∧ B.a ≠ 0 ∧ A.c ≠ 0 ∧ B.c ≠ 0 := by
  obtain ⟨a,b⟩ := mul_ne_zero_iff.mp (g.p.symm ▸ mul_ne_zero g.nz h.p : A.a*B.a ≠ 0)
  obtain ⟨c,d⟩ := mul_ne_zero_iff.mp (g.q.symm ▸ mul_ne_zero g.nz h.q : A.c*B.c ≠ 0)
  exact ⟨a,b,c,d⟩

theorem Fixed.wave (h : Fixed F s) : Wave F s := by
  rw [Wave,h.r,h.v,map_zero,map_zero]

theorem dprod (D : Op K) (x y : K) :
    D (x*y) = D x * y + x * D y := by
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  ring

theorem dsq (D : Op K) (x : K) : D (x^2) = 2*x*D x := by
  rw [sq,dprod]
  ring

theorem dcube (D : Op K) (x : K) : D (x^3) = 3*x^2*D x := by
  rw [pow_succ, dprod, dsq]
  ring

theorem dn (D : Op K) (n : ℕ) [n.AtLeastTwo] : D (ofNat(n) : K) = 0 :=
  D.map_natCast n

theorem ddiv (D : Op K) {x y : K} (a : D x = 0) (b : D y = 0) :
    D (x/y) = 0 := by
  simp [Derivation.leibniz_div,a,b]

theorem log_comm (D E : Op K) (c : Function.Commute D E) (x : K) :
    D (E x / x) = E (D x / x) := by
  rw [D.leibniz_div,E.leibniz_div,c x]
  simp only [smul_eq_mul]
  ring

/-- Differentiate f = g h where D f = 0. -/
theorem locked (D : Op K) {x y b : K} (a : b=x*y) (h : D b=0) :
    D x*y+x*D y = 0 := by rw [←dprod,←a,h]

end Cross
