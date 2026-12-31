module

public import PhysicsCAS.ScaleStability

/-! Exact rescalings for the eleven-field reference potential. The only
assumption on the winding function along the paths is degree minus eleven
in the last five lengths at fixed d_w. The inputs n,m,G can be real. -/
@[expose] public section
noncomputable section
namespace ScaleOrbit
open GaugeCeiling
set_option maxHeartbeats 3200000

structure Point where
  X : ℝ
  Y : ℝ
  U : ℝ
  V : ℝ
  F : ℝ
  W : ℝ
  Z : ℝ
  dx : ℝ
  dy : ℝ
  dw : ℝ
  b : ℝ
  n : ℝ
  m : ℝ
  G : ℝ
  D : ℝ

structure Terms where
  a : ℝ
  l : ℝ
  w : ℝ
  H : ℝ
  P : ℝ
  Q : ℝ
  B : ℝ
  C : ℝ
  D : ℝ

def Point.inner (v : Point) :=
  density v.X v.Y v.U v.V v.F v.W v.Z v.dx v.dy v.dw v.b v.n v.m v.G v.D

def Point.data (v : Point) : Terms :=
  let l := magnetic v.U v.V v.F v.Z
  ⟨bend v.X v.Y v.F,l,v.dw,2*charge/(3*v.Z*(v.X*v.U)^2),
   (l^2*v.dx^2+(charge*v.n/(v.X*v.V*v.W*v.Z)-l*v.dw*v.dx)^2)/4,
   (l^2*v.dy^2+(charge*v.m/(v.Y*v.U*v.W*v.Z)+l*v.dw*v.dy)^2)/4,
   32*charge*v.b^2/(v.Z*(v.X*v.Y)^2),
   (charge*(v.G+16*v.b^2)/(v.X*v.Y*v.F*v.Z)-l*v.dx*v.dy)^2/4,v.D⟩

/-- The last five lengths scale by s². Each winding vector scales by
the same factor so its inverse eleventh power scales by 1/s^22. -/
def Point.scale (v : Point) (i j s : ℝ) : Point :=
  ⟨v.X*s^5/i,v.Y*s^5/j,v.U*s^2,v.V*s^2,v.F*s^2,v.W*s^2,v.Z*s^2,
   v.dx*i/s^3,v.dy*j/s^3,v.dw,v.b,v.n,v.m,v.G,v.D/s^22⟩

def Point.volume (v : Point) := v.X*v.Y*v.U*v.V*v.F*v.W*v.Z

def Terms.orbit (z : Terms) (i j u : ℝ) :=
  i*j*u^6*((z.a*i*j-z.l)^2/4+z.l^2*z.w^2/4+z.H*i^2+
    u*(z.P*i^2+z.Q*j^2+z.B*(i*j)^2-z.D)+u^2*z.C*(i*j)^2)

def Terms.rescale (z : Terms) (i j s : ℝ) : Terms :=
  ⟨z.a*i*j/s^8,z.l/s^8,z.w,z.H*i^2/s^16,z.P*i^2/s^22,z.Q*j^2/s^22,
    z.B*(i*j)^2/s^22,z.C*(i*j)^2/s^28,z.D/s^22⟩

def Terms.energy (z : Terms) := z.orbit 1 1 1

theorem recover (v : Point) : v.data.energy=v.inner := by
  simp only [Point.data,Terms.energy,Terms.orbit,Point.inner,density,cost,rest,
    div_eq_mul_inv,mul_inv_rev,← inv_pow]
  ring

theorem volume (v : Point) {i j s : ℝ} (hi : 0 < i) (hj : 0 < j) :
    (v.scale i j s).volume*(i*j) = v.volume*s^20 := by
  simp only [Point.volume,Point.scale]
  field_simp

theorem transform (v : Point) (i j : ℝ) {s : ℝ} (hs : 0<s) :
    (v.scale i j s).data = v.data.rescale i j s := by
  have k : bend (v.X*s^5/i) (v.Y*s^5/j) (v.F*s^2) = bend v.X v.Y v.F*i*j/s^8 := by
    simp only [bend,div_eq_mul_inv,mul_inv_rev,inv_inv,← inv_pow]
    field_simp
  have b : magnetic (v.U*s^2) (v.V*s^2) (v.F*s^2) (v.Z*s^2) =
      magnetic v.U v.V v.F v.Z/s^8 := by
    simp only [magnetic,div_eq_mul_inv,mul_inv_rev,← inv_pow]
    ring
  simp only [Point.scale,Point.data,Terms.rescale,k,b,Terms.mk.injEq,true_and,and_true]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,← inv_pow]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring

theorem restriction (v : Point) (i j : ℝ) {s : ℝ} (hs : 0<s) :
    i*j/s^20 * (v.scale i j s).inner = v.data.orbit i j (1/s^6) := by
  rw [←recover,transform v i j hs]
  simp only [Terms.energy,Terms.orbit,Terms.rescale,div_eq_mul_inv,← inv_pow]
  ring

/-- Exact three-power restriction, with shears and b retained. -/
def radialA (z : Terms) := ((z.a-z.l)^2+z.l^2*z.w^2)/4 + z.H
def radialB (z : Terms) := z.P+z.Q+z.B-z.D

theorem radial (z : Terms) :
    z.orbit 1 1 = fun u => u^6*(radialA z + radialB z*u + z.C*u^2) := by
  funext u
  unfold Terms.orbit radialA radialB
  ring

/-- The distinguished direction found by eliminating all but
the curvature square from a second-order scale test. -/
def testPath (z : Terms) (t : ℝ) := z.orbit 1 t (1/t^2)

theorem fourPowers (z : Terms) :
    testPath z = ScaleStability.curve (z.P+z.C-z.D)
      (z.l^2*(1+z.w^2)/4 + z.H + z.Q + z.B) (z.a*z.l/2) (z.a^2/4) := by
  funext t
  by_cases h : t=0
  · simp [h,testPath,Terms.orbit,ScaleStability.curve]
  unfold testPath Terms.orbit ScaleStability.curve
  field_simp
  ring

end ScaleOrbit
