module

public import PhysicsCAS.Passive

/-! Driven reciprocal systems. Scalar identities work also in a commutative
ring of formal delay series, with no assumption about the pulse shape. -/
@[expose] public section
noncomputable section

namespace Drive

/-- Weighted adjacent terms in a discrete action, varied in one direction.
    S and M are the corresponding bilinear contractions. -/
theorem variation (a b s q u r h : ℝ) :
    (-(r*b)*h - a*h + ((2*h*s+h^2*q)/2) + u*h) =
    h*(-r*b-a+s+u)+h^2*q/2 := by ring

/-- On visible coordinates normalized so that the direct input map is I,
    a transverse readout removes an arbitrary scalar forcing. -/
theorem transverse {x y f r a b c d s t u v : ℝ}
    (hx : x=a-r*s+f*u) (hy : y=b-r*t+f*v) (h : c*u+d*v=0) :
    c*x+d*y = c*a+d*b-r*(c*s+d*t) := by
  linear_combination c*hx + d*hy + f*h

/-- A class-wide obstruction from four bounded residuals per time window.
    The denominator is the absolute sum of the unknown coefficients. -/
theorem residual {z0 z1 z2 z3 x0 x1 x2 x3 m0 m1 m2 m3 e : ℝ}
    (h : x0*z0+x1*z1+x2*z2+x3*z3=0)
    (h0 : |m0-x0| ≤ e) (h1 : |m1-x1| ≤ e) (h2 : |m2-x2| ≤ e) (h3 : |m3-x3| ≤ e) :
    |m0*z0+m1*z1+m2*z2+m3*z3| ≤ e*(|z0|+|z1|+|z2|+|z3|) := by
  have he : m0*z0+m1*z1+m2*z2+m3*z3 =
      ((m0-x0)*z0+(m1-x1)*z1)+((m2-x2)*z2+(m3-x3)*z3) := by linear_combination h
  rw [he]
  apply le_trans (abs_add_le _ _)
  apply le_trans (add_le_add (abs_add_le _ _) (abs_add_le _ _))
  rw [abs_mul,abs_mul,abs_mul,abs_mul]
  nlinarith only [mul_le_mul_of_nonneg_right h0 (abs_nonneg z0),
    mul_le_mul_of_nonneg_right h1 (abs_nonneg z1),mul_le_mul_of_nonneg_right h2 (abs_nonneg z2),
    mul_le_mul_of_nonneg_right h3 (abs_nonneg z3)]

/-- Eliminate a hidden field from the scalar visible block. -/
theorem schur {R : Type*} [CommRing R] {x y h a c p q z u v : R}
    (hx : a*x-z*p*h=u) (hy : a*y-z*q*h=v) (hh : c*h=z*(p*x+q*y)) :
    (a*c-z^2*p^2)*x-z^2*p*q*y = c*u ∧
    (a*c-z^2*q^2)*y-z^2*p*q*x = c*v := by
  constructor
  · linear_combination c*hx + z*p*hh
  · linear_combination c*hy + z*q*hh

/-- Excitations a*w and c*w give the same reduced right-hand side under
    the exchange of visible and hidden scalar operators. -/
theorem swap {R : Type*} [CommRing R] (x y a c p q z w : R) :
    (a*c-z^2*p^2)*x-z^2*p*q*y-c*(a*w) =
    (c*a-z^2*p^2)*x-z^2*p*q*y-a*(c*w) := by ring

/-- For a real rank-one coupling matrix the scalar diagonal shift must
    vanish. The two scalar operators are then fixed up to exchange. -/
theorem two_choices {a c k x y p q : ℝ}
    (hx : x^2=p^2+(k-c)*(a-k)) (hy : y^2=q^2+(k-c)*(a-k)) (h : x*y=p*q) :
    k=c ∨ k=a := by
  set d := (k-c)*(a-k)
  have hz : d*(d+p^2+q^2)=0 := by
    linear_combination -(q^2+d)*hx - x^2*hy + (x*y+p*q)*h
  have hd : d=0 := by
    rcases mul_eq_zero.mp hz with hd|hu
    · exact hd
    · nlinarith [sq_nonneg p,sq_nonneg q,sq_nonneg x,sq_nonneg y]
  rcases mul_eq_zero.mp hd with h|h
  · left; linarith
  · right; linarith

end Drive
