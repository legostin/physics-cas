module

public import PhysicsCAS.Rescale

/-! Mixed curvature of the three exact scale variations. This tests a
direction in all three coordinates at once. No invertibility is needed. -/
@[expose] public section
noncomputable section
namespace ScaleCurvature
open Dilation ScaleOrbit PowerTest Real
set_option maxHeartbeats 2900000

def R (z : Terms) := z.a^2/4+z.C-z.energy
def K (z : Terms) := z.P+z.Q+4*z.C-6*z.energy
def cost (z : Terms) := 4*(z.C-21*z.energy)-2*z.H+z.Q

def amp (n : ℕ) (r a t : ℝ) := power r (r^n*a) t

def moment (z : Terms) (i j : ℝ) (n : ℕ) (t : ℝ) :=
  let b := i+j+6
  amp n (b+2*i+2*j) (z.a^2/4) t + amp n (b+i+j) (-z.a*z.l/2) t +
  amp n b (z.l^2*(1+z.w^2)/4) t + amp n (b+2*i) z.H t +
  amp n (b+1+2*i) z.P t + amp n (b+1+2*j) z.Q t +
  amp n (b+1) (-z.D) t + amp n (b+2+2*i+2*j) z.C t

theorem derivative (z : Terms) (i j : ℝ) (n : ℕ) (t : ℝ) :
    HasDerivAt (moment z i j n) (moment z i j (n+1) t) t := by
  have d (r a : ℝ) : HasDerivAt (amp n r a) (amp (n+1) r a t) t := by
    unfold amp
    rw [pow_succ',mul_assoc]
    exact diff _ _ _
  exact (((((((d _ _).add (d _ _)).add (d _ _)).add (d _ _)).add (d _ _)).add
    (d _ _)).add (d _ _)).add (d _ _)

variable {z : Terms}

theorem profileEq (hb : z.B = 0) (i j t : ℝ) :
    z.orbit (exp (i*t)) (exp (j*t)) (exp t) = moment z i j 0 t := by
  have h : exp (6*t) = exp t ^ 6 := by simpa using exp_natCast_mul 6 t
  simp only [Terms.orbit,hb,moment,amp,power,pow_zero,one_mul,two_mul,add_mul,exp_add,h]
  ring

theorem mixed (hm : OrbitMin z) (hb : z.B = 0) (i j : ℝ) :
    0 ≤ moment z i j 2 0 := by
  let f := fun t : ℝ => (exp (i*t),exp (j*t),exp t)
  have one : f 0 = (1,1,1) := by simp [f]
  have m : IsLocalMin (moment z i j 0) 0 := by
    have he : (fun p : ℝ × ℝ × ℝ => z.orbit p.1 p.2.1 p.2.2) ∘ f =
        moment z i j 0 := funext (profileEq hb i j)
    rw [← he]
    exact IsLocalMin.comp_continuous (by rwa [one]) (by unfold f; fun_prop)
  exact (necessary (derivative z i j 0) (derivative z i j 1 0) m).2

theorem identities (hs : Stationary z) (hb : z.B = 0) :
    z.Q=z.H+z.P ∧ z.D=z.P+z.Q+2*z.C+6*z.energy ∧
    z.a*(z.l-z.a)/4=z.Q+z.C+z.energy/2 ∧
    (z.a-z.l)^2/4+z.l^2*z.w^2/4=z.C+7*z.energy-z.H := by
  obtain ⟨hq,hr,ha⟩ := balances hs
  unfold radialA at hr
  have e : z.energy=(z.a-z.l)^2/4+z.l^2*z.w^2/4+z.H+z.P+z.Q+z.B-z.D+z.C := by
    unfold Terms.energy Terms.orbit
    ring
  exact ⟨hq,by linarith,by linarith,by linarith⟩

theorem direction (hs : Stationary z) (hb : z.B = 0) (v : ℝ) :
    moment z (v+1/4) (v-1/4) 2 0 =
    8*R z*v^2+4*K z*v+cost z/2 := by
  obtain ⟨q,d,a,g⟩ := identities hs hb
  have l : -z.a*z.l/2 = -2*(z.a^2/4 + (z.Q+z.C+z.energy/2)) := by linarith
  have w : z.l^2*(1+z.w^2)/4 = z.a^2/4+2*(z.Q+z.C+z.energy/2)+
      z.C+7*z.energy-z.H := by linarith
  simp only [moment,amp,power,mul_zero,exp_zero,mul_one,R,K,cost,l,w,d,q]
  ring

theorem restriction (hm : OrbitMin z) (hb : z.B=0) (hr : 0<R z) :
    K z ^ 2 ≤ R z * cost z := by
  let v := -K z / (4*R z)
  have p := mixed hm hb (v+1/4) (v-1/4)
  rw [direction (stationary hm) hb] at p
  have eq : (8*R z*v^2+4*K z*v+cost z/2)*(2*R z) = R z*cost z-K z^2 := by
    unfold v
    field_simp
    ring
  exact sub_nonneg.mp (eq ▸ mul_nonneg p (by positivity : 0 ≤ 2*R z) :
    0 ≤ R z*cost z-K z^2)

end ScaleCurvature
