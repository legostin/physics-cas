module

public import PhysicsCAS.Repair

/-! Local mass-shell identifiability and finite-resolution null tests. -/
@[expose] public section
noncomputable section
namespace Resolve

/-- A common future measurement exists precisely at a gap of at most two radii. -/
theorem common (x z w : ℝ) :
    (∃ y : ℝ, |y-x| ≤ w ∧ |y-z| ≤ w) ↔ |x-z| ≤ 2*w := by
  simp only [abs_le]
  constructor
  · rintro ⟨y, ⟨hx, hx'⟩, hz, hz'⟩
    constructor <;> linarith
  · rintro ⟨h, h'⟩
    exact ⟨(x+z)/2, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem ratio {p q t : ℝ} (hq : 0 < q) : p/q ≤ t ↔ p-t*q ≤ 0 := by
  rw [div_le_iff₀ hq, sub_nonpos]

/-- A support certificate can also exclude every subset which cannot
    tell the same alternative from the same null solution. -/
theorem indistinguishable {ι : Type} (s : Set ι) (a b w : ι → ℝ)
    (h : ∀ i ∈ s, |a i-b i| ≤ 2*w i) :
    ∃ y : ι → ℝ, ∀ i ∈ s, |y i-a i| ≤ w i ∧ |y i-b i| ≤ w i := by
  refine ⟨fun i => (a i+b i)/2, ?_⟩
  intro i hi
  obtain ⟨l,u⟩ := abs_le.mp (h i hi)
  simp only [abs_le]
  constructor <;> constructor <;> linarith

/-- Squared angular slope at fixed areal inverse radius u.
    K=H/A and C=H times the squared relative mass. -/
def slope (u H K C e b : ℝ) := e*K-u^2*H-b*C

/-- Two distinct light impact parameters and one massive observation of
    each species identify all four coefficients at this radius. -/
theorem identify {u h k a b H K A B p q e f x y : ℝ}
    (hu : u ≠ 0) (hp : p ≠ q) (hx : x ≠ 0) (hy : y ≠ 0)
    (l : slope u h k 0 p 0 = slope u H K 0 p 0)
    (r : slope u h k 0 q 0 = slope u H K 0 q 0)
    (m : slope u h k a e x = slope u H K A e x)
    (n : slope u h k b f y = slope u H K B f y) :
    h = H ∧ k = K ∧ a = A ∧ b = B := by
  unfold slope at *
  have ek : k = K := sub_eq_zero.mp
    ((mul_eq_zero.mp (show (p-q)*(k-K)=0 by linarith)).resolve_left (sub_ne_zero.mpr hp))
  subst k
  have eh : h = H := sub_eq_zero.mp
    ((mul_eq_zero.mp (show u^2*(h-H)=0 by linarith)).resolve_left (pow_ne_zero 2 hu))
  subst h
  exact ⟨rfl, rfl,
    sub_eq_zero.mp ((mul_eq_zero.mp (show x*(a-A)=0 by linarith)).resolve_left hx),
    sub_eq_zero.mp ((mul_eq_zero.mp (show y*(b-B)=0 by linarith)).resolve_left hy)⟩

/-- A common conformal factor s changes the areal coordinate to u/s.
    Write J = 1 - u*s'/s so d(u/s)/du = J/s. -/
theorem conformal {s : ℝ} (hs : s ≠ 0) (u H K C e b J : ℝ) :
    slope (u/s) (H*J^2) (K*(J/s)^2) (C*(J/s)^2) e b =
    (J/s)^2*slope u H K C e b := by
  unfold slope
  field_simp

theorem invariant {a b z : ℝ} (hz : z ≠ 0) (ha : a ≠ 0) :
    (b*z-a*z)/(a*z) = (b-a)/a := by
  field_simp

/-- The same positive rescaling can remove both local mass factors iff
    the two species have equal positive factors. -/
theorem universal {a b : ℝ} (ha : 0 < a) :
    (∃ s : ℝ, 0 < s ∧ a/s = 1 ∧ b/s = 1) ↔ a = b := by
  constructor
  · rintro ⟨s,hs,x,y⟩
    rw [div_eq_iff hs.ne'] at x y
    exact x.trans y.symm
  · rintro rfl
    exact ⟨a, ha, div_self ha.ne', div_self ha.ne'⟩

/-- Conditional inversion of the two-PPN-parameter lunar model.
    B,G use units of 10^-4. W and the lunar result use 10^-13. -/
theorem lunar (B G W : ℝ) :
    let d := W - 445/1000*(4*B-G)
    50/89*(W-d)+G/4 = B := by
  dsimp
  ring

end Resolve
