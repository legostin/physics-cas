module

public import PhysicsCAS.Channels

/-! Algebraic certificates for the circle reduction and the torus curvature obstruction. -/
@[expose] public section
noncomputable section
namespace Uplift

set_option maxHeartbeats 2500000

/-- Restrict the map to the nonzero diagonal block of the prescribed Gram form. -/
theorem dimension {n m : ℕ} (H : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ))
    (G : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ)) (a : Fin n → ℝ)
    (nz : ∀ i, a i ≠ 0) (eq : ∀ v i, G (H v) i = a i * v i) : n ≤ m := by
  have hinj : Function.Injective H := by
    intro v w h
    funext i
    apply mul_left_cancel₀ (nz i)
    rw [← eq, ← eq, h]
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

/-- The untruncated geometry and radius equations determine the quadratic form.
E and B here are the two components of the curvature of the circle. -/
theorem gram {u v e b s : ℝ} (stress : u+v+e^2+b^2=4*s)
    (radius : v-u+3*(b^2-e^2)=0) :
    u = 2*s-2*e^2+b^2 ∧ v=2*s-2*b^2+e^2 := by
  constructor <;> linarith

/-- On the twist direction the required squared length is 2ρ(1-ρ). -/
theorem normBound {ρ : ℝ} (h : 0 ≤ 2*ρ-2*ρ^2) : ρ ≤ 1 := by
  by_contra! h1
  nlinarith

/-- Polarize the difference between two cubic tensors with the same gauge equations. -/
theorem polar {a b c d : ℝ} (h : a+b+c+d=0) (ha : a=0) (hd : d=0) :
    b = -c := by linarith

theorem cubic {V : Type*} (J : V → V) (onto : Function.Surjective J) (T : V → V → V → ℝ)
    (sym : ∀ a b c, T a b c = T b a c)
    (skew : ∀ a b c, T a b (J c) = -T a c (J b)) (a b c : V) : T a b c = 0 := by
  obtain ⟨z,rfl⟩ := onto c
  linarith [skew a b z, sym a z (J b), skew z a b, sym z b (J a),
            skew b z a, sym b a (J z)]

/-- Half the four-form equation, after using X·JX=0. -/
theorem gauge (x y t u e b : ℝ) :
    ((2*y-2*t*b+u*e)*b - (2*x-2*t*e-u*b)*e)/2 =
      -(x*e-y*b) + t*(e^2-b^2) + u*e*b := by ring

/-- The single-vector normalization fixes the Chern–Simons coefficient. -/
theorem single {g c : ℝ} (energy : g+1=4) (vertical : 2*g+2*c=0) :
    g=3 ∧ c= -3 := by constructor <;> linarith

/-- The radial null inequality forces the internal jets to vanish. -/
theorem freeze {a b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : 0 ≤ -a^2/2-b/4-c/2) : a=0 ∧ b=0 ∧ c=0 := by
  have ha : a^2=0 := by nlinarith
  exact ⟨sq_eq_zero_iff.mp ha,by linarith,by linarith⟩

def time (s L h G E : ℝ) := s-L-h/2-G-E/2
def space (s L h G E B : ℝ) := s+3*L+3*h/2-G+E/2-B
def fibre (h E B : ℝ) := -h+(B-E)/2

/-- The magnetic energy drops out for every torus dimension. -/
theorem cone (d s L h g k E B : ℝ) :
    ((3*time s L h g E + space s L h k E B)/2 +
      (d*time s L h g E + fibre h E B)) =
    (d+2)*s-d*L-(d+2)*(h+E)/2-(d+3/2)*g-k/2 := by
  unfold time space fibre
  ring

theorem necessary {d s L h g k E B : ℝ} (hd : 1 ≤ d)
    (hh : 0 ≤ h) (hg : 0 ≤ g) (hk : 0 ≤ k) (he : 0 ≤ E)
    (horizontal : 0 ≤ 3*time s L h g E + space s L h k E B)
    (vertical : 0 ≤ d*time s L h g E + fibre h E B) :
    d*L ≤ (d+2)*s := by
  have dh : 0 ≤ (d+2)*(h+E) := mul_nonneg (by linarith) (by linarith)
  have dg : 0 ≤ (d+3/2)*g := mul_nonneg (by linarith) hg
  linarith [cone d s L h g k E B]

theorem exclude {d s L : ℝ} (hd : 1 ≤ d) (hs : 0 ≤ s) (bad : 3*s < L)
    (bound : d*L ≤ (d+2)*s) : False := by
  nlinarith [mul_lt_mul_of_pos_left bad (by linarith : 0 < d)]

def lapse (q l x : ℝ) := x^2-2*x^3+q*x^4-l

/-- A magnetic connection saturating the angular inequality works everywhere
in the static interval on this side of the parameter boundary. -/
theorem threshold {q l x : ℝ} (hq : 1 ≤ q) (hl : q ≤ 16*l)
    (hx : 0 < x) (hp : 0 < lapse q l x) : l < q*x^4 := by
  unfold lapse at hp
  by_cases h : 1 ≤ 2*x
  · nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg x)]
  · have hx2 : x^2 ≤ 1/4 := by nlinarith
    have hx4 : x^4 ≤ 1/16 := by nlinarith [sq_nonneg x]
    have hu : x*(1-x) ≤ 1/4 := by nlinarith [sq_nonneg (x-1/2)]
    have h0 : 0 ≤ x*(1-x) := by nlinarith
    have hz : (x*(1-x))^2 ≤ 1/16 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hx4 (sub_nonneg.mpr hq)]

theorem magnetic {s l : ℝ} (h : l ≤ s) :
    (4*s-4*s)/2 = 0 ∧ 0 ≤ (4*s-6*l+2*s)/2 := by
  constructor <;> linarith

end Uplift
