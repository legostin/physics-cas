module

public import PhysicsCAS.PlaneLimit

/-! Retain information from the two shear equations even after the
individual shears have been eliminated from the scale tests. -/
@[expose] public section
noncomputable section
namespace PlaneContraction
open ScaleOrbit FluxBalance Dilation LeadingFields WindingTrial CeilingBudget
  ScaleCurvature OddLattice
set_option maxHeartbeats 2600000

def sumPQ (z : Terms) := z.P+z.Q
def correction (z : Terms) := sumPQ z^2-6*Z z*sumPQ z

theorem sum_eq (s : State) : sumPQ s.terms = X s+Y s := by
  simp only [sumPQ,X,Y,State.terms]
  ring

theorem small {z : Terms} (hd : Domain z) (hs : Stationary z) (hb : z.B=0)
    (he : 0<z.energy) : sumPQ z ≤ L z/2 ∧ z.C ≤ L z/4 := by
  obtain ⟨q,_,a,_⟩ := identities hs hb
  have h : z.a*(z.l-z.a)/4 ≤ L z/4 := by
    unfold L
    linarith [sq_nonneg (2*z.a-z.l)]
  obtain ⟨_,_,hh,hp,_,hc⟩ := hd
  unfold sumPQ
  constructor <;> linarith

variable {s : State}

theorem coupled (hx : s.l*s.x=s.w*s.p+s.T*s.y) (hy : s.l*s.y= -s.w*s.q+s.T*s.x)
    (hc : s.terms.C ≤ L s.terms/4) : X s ≤ 4*s.w^2*Y s := by
  have e : (s.l*s.x)^2+(s.l*s.y)^2 ≤
      2*s.w^2*(s.p^2+s.q^2)+2*s.T^2*(s.x^2+s.y^2) := by
    rw [hx,hy]
    linarith [sq_nonneg (s.w*s.p-s.T*s.y),sq_nonneg (s.w*s.q+s.T*s.x)]
  simp only [L,State.terms] at hc
  unfold X Y
  linarith [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ s.x^2+s.y^2)]

theorem variation (hc : X s ≤ 4*s.w^2*Y s) :
    (cross s.terms-shear s)^2 ≤ (2*s.w*Y s)^2 := by
  have e := mul_le_mul_of_nonneg_right hc (by unfold Y; positivity : 0 ≤ Y s)
  simp only [X,Y,cross,L,shear,State.terms] at e ⊢
  linarith [sq_nonneg (s.l*s.x*s.q+s.l*s.y*s.p)]

theorem compare (hc : X s ≤ 4*s.w^2*Y s) :
    cross s.terms ^ 2 ≤ shear s ^ 2 + 4*(L s.terms*s.terms.w^2)*Y s := by
  have h := variation hc
  have d : |cross s.terms - shear s| ≤ |2*s.w*Y s| :=
    (sq_le_sq.mp h)
  have y : 0≤Y s := by unfold Y; positivity
  have l : 0≤L s.terms := by unfold L; positivity
  have e : cross s.terms*(cross s.terms-shear s) ≤ |cross s.terms| * |2*s.w*Y s| :=
   (le_abs_self (cross s.terms*(cross s.terms-shear s))).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left d (abs_nonneg _))
  rw [← abs_mul] at e
  have id : cross s.terms*(2*s.w*Y s) = 2*(L s.terms*s.terms.w^2)*Y s := by
    change L s.terms*s.w*(2*s.w*Y s) = 2*(L s.terms*s.w^2)*Y s
    ring
  rw [id,abs_of_nonneg (by positivity)] at e
  linarith [sq_nonneg (cross s.terms-shear s)]

end PlaneContraction
