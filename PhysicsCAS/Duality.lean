module

public import PhysicsCAS.Index

/-! Conjugacy of radial wave operators and inverse recovery of a two-channel law. -/
@[expose] public section
noncomputable section
namespace Duality

set_option maxHeartbeats 2400000

/-- Value of ((p ∂x)² + E - V) on a second jet. -/
def wave (p dp V E f df ddf : ℝ) := p^2*ddf + p*dp*df + (E-V)*f

theorem pullback {p dp q dq s ds k V W : ℝ}
    (speed : p*s = k*q) (deriv : dp*s+p*ds = k*dq*s)
    (barrier : V=k^2*W) (E f df ddf : ℝ) :
    wave p dp V (k^2*E) f (s*df) (s^2*ddf+ds*df) =
      k^2 * wave q dq W E f df ddf := by
  unfold wave
  linear_combination ((p*s+k*q)*ddf+k*dq*df)*speed + p*df*deriv - f*barrier

/-- Only a constant amplitude can be used in this point transformation. -/
theorem amplitude {p s w dw j : ℝ} (hp : p ≠ 0) (hs : s ≠ 0)
    (velocity : j=0) (first : 2*p^2*s*dw + w*j=0) : dw = 0 := by
  rw [velocity, mul_zero, add_zero] at first
  exact (mul_eq_zero.mp first).resolve_left (by positivity)

def speed (q l x : ℝ) := x^2 - 2*x^3 + q*x^4 - l
def weight (c q L a x : ℝ) := L - a*x + c*q*x^2
def branch (h g b q L a : ℝ) := a*(a-h)-g*q*(L-b)
def q1 (t : ℝ) := 9*t*(t+1)/(2*(2*t+1)^2)
def q2 (t : ℝ) := 9*(t+1)/(2*(t+2)^2)
def slope (t : ℝ) := -t*(t+2)/(2*t+1)
def shift (t : ℝ) := (t+2)/3
def coord (t x : ℝ) := shift t + slope t*x
def other (t l : ℝ) := (shift t)^2*(1-shift t)/2+(slope t)^2*t*l
def rootB (t c L N : ℝ) := (N-t*L+c*(t+1)/2)/shift t
def rootA (t c z : ℝ) := (3*c*(t+1)-(t+2)*z)/(2*t+1)

theorem geometry {t : ℝ} (ht : 0 < t) (l x : ℝ) :
    speed (q2 t) (other t l) (coord t x) = (slope t)^2*t*speed (q1 t) l x := by
  unfold speed other coord q1 q2 shift slope
  field_simp
  ring

theorem transport {t : ℝ} (ht : 0 < t) (c L N x : ℝ) :
    weight c (q2 t) N (rootB t c L N) (coord t x) =
      t * weight c (q1 t) L (rootA t c (rootB t c L N)) x := by
  unfold weight rootA rootB coord q1 q2 shift slope
  field_simp
  ring

theorem exterior {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (0 < x ∧ x < (2*t+1)/(3*t)) ↔ (0 < coord t x ∧ coord t x < shift t) := by
  unfold coord slope shift
  have h : 0 < (2*t+1) := by positivity
  have e : 0 < (t+2)/3 + -t*(t+2)/(2*t+1)*x ↔ x < (2*t+1)/(3*t) := by
    rw [lt_div_iff₀ (by positivity : 0 < 3*t)]
    rw [← mul_lt_mul_iff_right₀ h, mul_zero]
    have he : (2*t+1)*((t+2)/3 + -t*(t+2)/(2*t+1)*x) =
        (t+2)/3*((2*t+1)-x*(3*t)) := by field_simp; ring
    rw [he, mul_pos_iff_of_pos_left (by positivity : 0 < (t+2)/3), sub_pos]
  have u : -t*(t+2)/(2*t+1) < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by positivity)) h
  rw [e, add_lt_iff_neg_left, and_comm]
  exact and_congr_right fun _ => ⟨mul_neg_of_neg_of_pos u, fun hneg => by
    by_contra! hx
    exact hneg.not_ge (mul_nonneg_of_nonpos_of_nonpos u.le hx)⟩

theorem angular {t : ℝ} (ht : 0 < t) (L N : ℝ) :
    (shift t)^2 * branch 6 4 2 (q2 t) N (rootB t 4 L N) =
      L*(L-2)*t^2-2*L*N*t+N*(N-2) := by
  unfold shift branch rootB q2 shift
  field_simp
  ring

/-- After the two leading ladder coefficients are set, one other pair
with t ≠ 1 imposes an independent condition. -/
theorem cross {t : ℝ} (ht : 0 < t) (b c d L N : ℝ) :
    branch (2*c-2*d^2) (4*d^2) b (q1 t) L (rootA t c (rootB t c L N)) -
      ((t+2)/(2*t+1))^2 * branch (2*c-2*d^2) (4*d^2) b (q2 t) N (rootB t c L N) =
      3*(t-1)*(t+1)*(6*b*d^2-c^2+c*d^2)/(2*t+1)^2 := by
  unfold branch q1 q2 rootA rootB shift
  field_simp
  ring

theorem selected {t L N : ℝ} (ht : 0 < t)
    (rule : L*(L-2)*t^2-2*L*N*t+N*(N-2)=0) :
    branch 6 4 2 (q1 t) L (rootA t 4 (rootB t 4 L N)) = 0 ∧
    branch 6 4 2 (q2 t) N (rootB t 4 L N) = 0 := by
  have h := (angular ht L N).trans rule
  have hp : 0 < shift t := by unfold shift; positivity
  have hb := (mul_eq_zero.mp h).resolve_left (by positivity)
  have ha := cross ht 2 4 1 L N
  norm_num at ha
  rw [hb] at ha
  exact ⟨by simpa using ha, hb⟩

theorem ladder (c h g b n d : ℝ) :
    branch h g b (q2 1) (n*(n+1)) (rootB 1 c ((n+d)*(n+d+1)) (n*(n+1))) =
    (4*d^2-g)*n^2 + (-4*c*d+4*d^3+4*d^2+2*d*h-g)*n +
      (c-d*(d+1))*(c-d*(d+1)-h)+b*g := by
  unfold branch q2 rootB shift
  ring

private theorem discrete {b d : ℕ} (hb : 0 < b) (hd : 0 < d)
    (rel : (2*(b:ℝ)-1)^2=(4*b+1)*d^2) : b=2 ∧ d=1 := by
  have eq : (4*(b:ℤ)+1)*(4*(d:ℤ)^2-4*b+5) = 9 := by
    have he : (4*(b:ℝ)+1)*(4*(d:ℝ)^2-4*b+5) = 9 := by
      linear_combination -4*rel
    exact_mod_cast he
  have hp : 0 < 4*(b:ℤ)+1 := by positivity
  have hk : 0 < 4*(d:ℤ)^2-4*b+5 := by
    apply pos_of_mul_pos_right _ hp.le
    rw [eq]
    norm_num
  have hu : 4*(b:ℤ)+1 ≤ 9 := by
    rw [← eq]
    exact le_mul_of_one_le_right hp.le (by omega)
  have h2 : b=1 ∨ b=2 := by omega
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  rcases h2 with he|he
  · rw [he] at rel
    norm_num at rel
    nlinarith
  · rw [he] at rel
    norm_num at rel
    exact ⟨he,rel.resolve_right (by linarith)⟩

/-- Uniqueness in the two-channel template. No upper cutoff on the gap
or on the integer shift in spherical harmonic levels. -/
theorem recover {c h g : ℝ} {b d : ℕ} (hd : 0 < d) (hh : 0 < h)
    (lead : 4*(d:ℝ)^2-g=0)
    (mid : -4*c*d+4*(d:ℝ)^3+4*(d:ℝ)^2+2*d*h-g=0)
    (low : (c-d*(d+1))*(c-d*(d+1)-h)+b*g=0)
    (extra : 6*b*(d:ℝ)^2-c^2+c*d^2=0) :
    d=1 ∧ b=2 ∧ c=4 ∧ h=6 ∧ g=4 := by
  have hp : 0 < (d:ℝ) := by positivity
  have he : h=2*c-2*(d:ℝ)^2 := by
    apply mul_left_cancel₀ (show (2:ℝ)*d ≠ 0 by positivity)
    linear_combination mid-lead
  have ge : g=4*(d:ℝ)^2 := by linarith
  rw [ge, he] at low
  have hl : (c-(d:ℝ)^2)^2=(4*b+1)*d^2 := by linear_combination -low
  have hc : c-(d:ℝ)^2=2*b-1 := by
    apply mul_left_cancel₀ (show (d:ℝ)^2 ≠ 0 by positivity)
    linear_combination -extra-hl
  have hb : 0 < b := by
    by_contra! h0
    have hz : b=0 := by omega
    rw [hz] at hc
    norm_num at hc
    linarith
  rw [hc] at hl
  obtain ⟨h2,h1⟩ := discrete hb hd hl
  rw [h1,h2] at hc
  rw [h1] at he ge
  norm_num at he ge hc
  exact ⟨h1,h2,by linarith,by linarith,by linarith⟩


/-- The second eigenvalue equation for one member of a putative ladder. -/
def rung (t c h g b d n : ℝ) :=
  branch h g b (q2 t) (n*(n+1)) (rootB t c ((n+d)*(n+d+1)) (n*(n+1)))

private theorem scaled {t : ℝ} (ht : 0 < t) (c h g b d n : ℝ) :
    (shift t)^2 * rung t c h g b d n =
      let y := n*(n+1) - t*((n+d)*(n+d+1)) + c*(t+1)/2
      y*(y-h*shift t) - g*(t+1)/2*(n*(n+1)-b) := by
  unfold rung branch rootB q2 shift
  dsimp
  field_simp
  ring

/-- Five consecutive matches on one pair already fix the background parameter. -/
theorem five {t c h g b d n : ℝ} (ht : 0 < t)
    (m0 : rung t c h g b d n = 0)
    (m1 : rung t c h g b d (n+1) = 0)
    (m2 : rung t c h g b d (n+2) = 0)
    (m3 : rung t c h g b d (n+3) = 0)
    (m4 : rung t c h g b d (n+4) = 0) : t = 1 := by
  have eq : 24*(1-t)^2 = (shift t)^2 * rung t c h g b d n -
       4*((shift t)^2 * rung t c h g b d (n+1)) +
       6*((shift t)^2 * rung t c h g b d (n+2)) -
       4*((shift t)^2 * rung t c h g b d (n+3)) +
       (shift t)^2 * rung t c h g b d (n+4) := by
    simp only [scaled ht]
    ring
  rw [m0, m1, m2, m3, m4] at eq
  nlinarith [sq_nonneg (t-1)]

/-- Five consecutive angular matches and one match on different backgrounds
in the derived geometry suffice for recovery. -/
theorem identify {t v c h g n L N : ℝ} {b d : ℕ} (ht : 0 < t) (hv : 0 < v)
    (hne : v ≠ 1) (hd : 0 < d) (hh : 0 < h)
    (m0 : rung t c h g b d n = 0)
    (m1 : rung t c h g b d (n+1) = 0)
    (m2 : rung t c h g b d (n+2) = 0)
    (m3 : rung t c h g b d (n+3) = 0)
    (m4 : rung t c h g b d (n+4) = 0)
    (left : branch h g b (q1 v) L (rootA v c (rootB v c L N)) = 0)
    (right : branch h g b (q2 v) N (rootB v c L N) = 0) :
    t=1 ∧ d=1 ∧ b=2 ∧ c=4 ∧ h=6 ∧ g=4 := by
  have te := five ht m0 m1 m2 m3 m4
  subst t
  refine ⟨rfl, ?_⟩
  unfold rung at m0 m1 m2
  rw [ladder] at m0 m1 m2
  have lead : 4*(d:ℝ)^2-g=0 := by linear_combination (m2-2*m1+m0)/2
  have mid : -4*c*d+4*(d:ℝ)^3+4*(d:ℝ)^2+2*d*h-g=0 := by
    linear_combination m1 - m0 - (2*n+1)*lead
  have low : (c-d*(d+1))*(c-d*(d+1)-h)+b*g=0 := by
    linear_combination m0 - n^2*lead - n*mid
  refine recover hd hh lead mid low ?_
  have hp : 0 < (d:ℝ) := by positivity
  have he : h=2*c-2*(d:ℝ)^2 := by
    apply mul_left_cancel₀ (show (2:ℝ)*d ≠ 0 by positivity)
    linear_combination mid-lead
  have ge : g=4*(d:ℝ)^2 := by linarith
  rw [he, ge] at left right
  have diff := cross hv b c d L N
  rw [left,right,mul_zero,sub_zero] at diff
  have nz : v-1 ≠ 0 := sub_ne_zero.mpr hne
  have zero := (div_eq_zero_iff.mp diff.symm).resolve_right (by positivity)
  exact (mul_eq_zero.mp zero).resolve_left (by positivity)

end Duality
