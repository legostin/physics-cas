module

public import PhysicsCAS.PlanePressure

/-! Eliminate the shear work by a sum of squares, then optimise over
all real ratios of displacement. -/
@[expose] public section
noncomputable section
namespace PlaneContraction
open ScaleOrbit FluxBalance Dilation LeadingFields WindingTrial CeilingBudget
  ScaleCurvature OddLattice
set_option maxHeartbeats 2200000

def I (z : Terms) := gap z+2*A z+z.C+z.energy/2+z.P+z.Q
def J (z : Terms) := z.l^2*z.w^2/4+z.P+z.Q+z.energy/2
def cross (z : Terms) := L z*z.w

theorem complete (s : State) (k : ℝ) :
    I s.terms+2*k*cross s.terms+k^2*J s.terms = response s k+
      ((s.p+k*s.l*s.x)^2+(s.q-k*s.l*s.y)^2)/4 := by
  simp only [I,J,cross,response,M,X,Y,State.E,State.terms,shear,L]
  ring

theorem discriminant {p q r : ℝ} (hr : 0 < r)
    (h : ∀ k : ℝ, 0 ≤ p+2*k*q+k^2*r) : q^2 ≤ p*r := by
  have b := mul_nonneg (h (-q/r)) hr.le
  have e : (p+2*(-q/r)*q+(-q/r)^2*r)*r = p*r-q^2 := by field_simp; ring
  rw [e] at b
  exact sub_nonneg.mp b

theorem matrix {s : State} (he : 0<s.E) (hm : ∀ k, 0 ≤ response s k) :
    cross s.terms ^ 2 ≤ I s.terms*J s.terms := by
  have h : 0 < J s.terms := by
    unfold State.E at he
    simp only [J,State.terms] at he ⊢
    positivity
  apply discriminant h
  intro k
  rw [complete]
  exact add_nonneg (hm k) (by positivity)

def available (z : Terms) :=
  A z^2+(2*A z+z.C+z.energy/2+z.P+z.Q)*(Z z+z.P+z.Q+z.energy/2)-
    (2*z.Q+z.C+2*z.energy)*Z z

variable {z : Terms}

theorem identity (hs : Stationary z) (hb : z.B=0) :
    available z-Z z*R z = I z*J z-cross z^2+gap z*z.C := by
  obtain ⟨_,_,a,w⟩ := identities hs hb
  have e : L z - R z = gap z + 2*z.Q + z.C + 2*z.energy := by
    unfold L R
    unfold gap
    linarith
  have b : L z*gap z=(A z+gap z)^2 := by unfold L gap A; ring
  have f : Z z=gap z+L z*z.w^2 := by unfold Z gap L; linarith
  have j : J z=Z z-gap z+z.P+z.Q+z.energy/2 := by rw [J,f,L]; ring
  rw [available,I,j,cross,show R z = L z-(gap z+2*z.Q+z.C+2*z.energy) by linarith]
  linear_combination -b - L z*f

theorem restriction (hd : Domain z) (hm : OrbitMin z) (hb : z.B=0) (he : 0<z.energy)
    (hp : cross z ^ 2 ≤ I z*J z) : Z z*K z^2-available z*cost z ≤ 0 := by
  have h := identity (stationary hm) hb
  have e : Z z*R z ≤ available z := by
    rw [←sub_nonneg,h]
    exact add_nonneg (sub_nonneg.mpr hp) (mul_nonneg (by unfold gap; positivity)
      hd.2.2.2.2.2)
  have hr : 0 < R z := by unfold R; linarith [radialCost hm,sq_nonneg z.a]
  have hk := ScaleCurvature.restriction hm hb hr
  have hz : 0 ≤ Z z := by
    unfold Z
    rw [←(identities (stationary hm) hb).2.2.2]
    positivity
  have ht := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans hk) hr
  rw [sub_nonpos]
  calc
    _ ≤ Z z*(R z*cost z) := mul_le_mul_of_nonneg_left hk hz
    _ = Z z*R z*cost z := (mul_assoc ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right e ht

end PlaneContraction
