module

public import PhysicsCAS.DuoPlane
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1300000
@[expose] public section
noncomputable section
namespace Cross.Duo

variable {K : Type*} [Field K] [CharZero K]

/-! The weights obey a nonlinear equation because only their
reciprocals are required to solve the linear wave equation. -/

variable {F : Frame K} {A B : Ray K} {Q : Sky K} {x y S T : K}

theorem reciprocal {D E : Op K} (nz : S≠0) (e : x*S=1) (h : D (E S)=0) :
    invWave D E x := by
  have a := congrArg D e
  have b := congrArg E e
  have c := congrArg D b
  rw [dprod,D.map_one_eq_zero] at a
  rw [dprod,E.map_one_eq_zero] at b
  rw [dprod E,map_add,dprod,dprod,h,E.map_one_eq_zero,map_zero] at c
  unfold invWave
  apply mul_right_cancel₀ nz
  linear_combination x*c-E x*a-D x*b

theorem weight (i : S≠0) (w : Wave F S) (r : F.r S⁻¹=0) :
    invWave F.u F.v S⁻¹ := by
  have e := zero_inverse F.r r
  rw [inv_inv] at e
  exact reciprocal i (inv_mul_cancel₀ i) (by rw [w,e,map_zero])

omit [CharZero K] in
theorem Blend.coefficients (u : Blend Q A B x y) :
    mv x y A.a B.a=Q.p ∧ 2*side x y A.a A.b B.a B.b=Q.k ∧
    2*mid x y A.a A.b A.c B.a B.b B.c=Q.m ∧
    2*side x y A.c A.b B.c B.b=Q.n ∧ mv x y A.c B.c=Q.q := by
  rw [←u]
  simp only [add,mul,square,product,mv,mid,side]
  constructor
  · ring
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem half {D : Op K} {a b : K} (h : D b=0) (e : 2*a=b) : D a=0 := by
  rw [←e,dprod,dn] at h
  linear_combination h/2

theorem Blend.shape (h : Travel F Q) (u : Blend Q A B S⁻¹ T⁻¹)
    (a : Plane F A) (b : Plane F B) (l : S≠0) (r : T≠0) :
    Shape F.u F.v A.a A.b A.c B.a B.b B.c S⁻¹ T⁻¹ := by
  obtain ⟨p,k,m,n,q⟩ := u.coefficients
  exact ⟨F.uv,inv_ne_zero l,inv_ne_zero r,
    a.1.1,a.2.1.v,a.2.2.1,b.1.1,b.2.1.v,b.2.2.1,a.2.1.u,b.2.1.u,
    by rw [p];exact h.moves, by rw [q];exact h.other,
    by rw [p,h.vp], by rw [q,h.uq],half h.k.u k,half h.k.v k,
    half h.n.v n,half h.n.u n,half h.m.u m,half h.m.v m⟩

theorem Blend.odd (h : Travel F Q) (u : Blend Q A B S⁻¹ T⁻¹)
    (a : Plane F A) (b : Plane F B) (l : S≠0) (r : T≠0) :
    Q.k=0 ∧ Q.n=0 := by
  have g := u.shape h a b l r
  obtain ⟨_,k,_,n,_⟩ := u.coefficients
  have j (V W : Ray K) (x y : K) (q : Shape F.u F.v V.a V.b V.c W.a W.b W.c x y) :
      V.a*V.b=0 ∧ V.c*V.b=0 := by
    by_cases p : V.b=0
    · simp [p]
    simp [q.isolated p,q.flip.isolated p]
  obtain ⟨z,w⟩ := j A B _ _ g
  obtain ⟨z',w'⟩ := j B A _ _ g.exchange
  constructor
  · simp [←k,side,mul_assoc,z,z']
  simp [←n,side,mul_assoc,w,w']

theorem Blend.adapt (h : Travel F Q) (u : Blend Q A B S⁻¹ T⁻¹)
    (a : Plane F A) (b : Plane F B) (l : S≠0) (r : T≠0) (i : Wave F S) (j : Wave F T) :
    Settings F.u F.v A.a A.b A.c B.a B.b B.c S⁻¹ T⁻¹ := by
  exact ⟨u.shape h a b l r,weight l i (u.inherit h a b).2,
    weight r j (u.swap.inherit h b a).2⟩

theorem Blend.transverse (h : Travel F Q) (u : Blend Q A B S⁻¹ T⁻¹)
    (a : Plane F A) (b : Plane F B) (l : S≠0) (r : T≠0) (i : Wave F S) (j : Wave F T) :
    Pure Q ∧ A.b=0 ∧ B.b=0 ∧
    (F.l S=0 ∧ F.r S=0) ∧ (F.l T=0 ∧ F.r T=0) := by
  obtain ⟨_,k,m,n,_⟩ := u.coefficients
  obtain ⟨c,d,g⟩ := (u.adapt h a b l r i j).no_middle
  obtain ⟨p,q⟩ := u.inherit h a b
  obtain ⟨z,w⟩ := u.swap.inherit h b a
  refine ⟨⟨?_,?_,?_⟩,c,d,?_,?_⟩
  · simp [←k,side,c,d]
  · rw [←m,g,mul_zero]
  · simp [←n,side,c,d]
  · simpa using And.intro (zero_inverse _ p) (zero_inverse _ q)
  simpa using And.intro (zero_inverse _ z) (zero_inverse _ w)

end Cross.Duo
