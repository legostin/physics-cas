module

public import PhysicsCAS.Virial
public import PhysicsCAS.Segment

/-! Half-turns of a periodic two-field system. Keep absolute energy under translations. -/
@[expose] public section
noncomputable section
namespace SaddleLaw
open Real Set
set_option maxHeartbeats 1800000

def flip (s : Bool) (x : ℝ) := if s then π-x else x
def sign (s : Bool) : ℝ := if s then -1 else 1

theorem sine (s : Bool) (x : ℝ) : sin (flip s x)=sin x := by
  cases s <;> simp [flip,sin_pi_sub]

theorem cosine (s : Bool) (x : ℝ) : cos (flip s x)=sign s*cos x := by
  cases s <;> simp [flip,sign,cos_pi_sub]

def clock (P x y : ℝ) := P^2*sin x*sin y
def first (P x y : ℝ) := P*sin x*cos y
def second (P x y : ℝ) := P*cos x*sin y
def norm (P x y : ℝ) := first P x y ^ 2 + second P x y ^ 2
def cross (P x y : ℝ) := first P x y * second P x y

theorem signals (P x y : ℝ) (i j : Bool) :
    clock P (flip i x) (flip j y)=clock P x y ∧
    norm P (flip i x) (flip j y)=norm P x y ∧
    cross P (flip i x) (flip j y)=sign i*sign j*cross P x y := by
  simp only [clock,norm,cross,first,second,sine,cosine]
  cases i <;> cases j <;> norm_num [sign]

theorem mode (x : ℝ) (k : ℤ) :
    1-cos (x+k*π)=(1-(-1:ℝ)^k)+(-1:ℝ)^k*(1-cos x) := by
  rw [cos_add_int_mul_pi]
  ring

theorem stationary (k : ℤ) (x : ℝ) : x*sin (k*π)=0 := by
  rw [sin_int_mul_pi,mul_zero]

theorem path (P : ℝ) {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    2*P^2*c*(1-cos t) ≤ 4*P^2*c := by
  linarith only [mul_le_mul_of_nonneg_left (neg_one_le_cos t) (mul_nonneg (sq_nonneg P) hc)]

theorem localPath {P c s t : ℝ} (hp : 0<P) (hc : 0 ≤ c) (hs : s ≤ 1) :
    2*P^2*c*s*(1-cos (t/P)) ≤ c*t^2 := by
  have h := mul_le_mul_of_nonneg_left (EvolveLaw.potential hp t).1 hc
  have h' := mul_le_mul_of_nonneg_right hs
    (show 0 ≤ 2*P^2*c*(1-cos (t/P)) from
      mul_nonneg (by positivity) (sub_nonneg.mpr (cos_le_one _)))
  linarith

theorem constant {x U E B : ℝ} (h : |x-2*U| ≤ E) (hb : 0 ≤ B) :
    |x-2*(U+B/2)| ≤ E+B := by
  rw [abs_le] at h ⊢
  constructor <;> linarith

theorem absolute {T V B U E : ℝ} (h : T+2*V ≤ U) (hu : B+U ≤ E) :
    T+2*(V+B/2) ≤ E := by linarith

/-- Bound the product without multiplying the slow error by the large slow coordinate. -/
theorem product {x y r s X Y d e : ℝ} (hx : |x| ≤ X) (hy : |s| ≤ Y)
    (h : |x-r| ≤ d) (k : |y-s| ≤ e) :
    |x*y-r*s| ≤ Y*d+X*e := by
  rw [show x*y-r*s=s*(x-r)+x*(y-s) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul hy h (abs_nonneg _) ((abs_nonneg _).trans hy))
    (mul_le_mul hx k (abs_nonneg _) ((abs_nonneg _).trans hx))

theorem rotate {a b s u v : ℝ} (ha : |a| ≤ u) (hb : |b| ≤ v) :
    |(a-s*b)/Real.sqrt (1+s^2)| ≤ u+|s| * v := by
  have h : 1 ≤ Real.sqrt (1+s^2) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith [sq_nonneg s]
  rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ Real.sqrt (1+s^2))]
  apply (div_le_self (abs_nonneg _) h).trans
  apply (abs_sub _ _).trans
  rw [abs_mul]
  exact add_le_add ha (mul_le_mul_of_nonneg_left hb (abs_nonneg _))

/-- An exact orbit involution for a separable even-harmonic control. -/
theorem solution {P c : ℝ} (hp : 0<P) {x v : ℝ → ℝ}
    (h : ∀ t, HasDerivAt x (v t) t)
    (a : ∀ t, HasDerivAt v (-2*P*c*sin (2*x t/P)) t) (t : ℝ) :
    HasDerivAt (fun r => π*P-x r) (-v t) t ∧
    HasDerivAt (fun r => -v r) (-2*P*c*sin (2*(π*P-x t)/P)) t := by
  constructor
  · simpa using (h t).const_sub (π*P)
  · rw [show 2*(π*P-x t)/P=2*π-2*x t/P by field_simp,sin_two_pi_sub]
    convert (a t).neg using 1
    ring

theorem exactEnergy {P : ℝ} (hp : 0<P) (c x v : ℝ) :
    (-v)^2+2*P^2*c*(1-cos (2*(π*P-x)/P)) =
       v^2+2*P^2*c*(1-cos (2*x/P)) := by
  rw [show 2*(π*P-x)/P=2*π-2*x/P by field_simp,cos_two_pi_sub]
  ring

theorem split (d s n p : ℝ) :
    d*(s*n+2*p)-d*(s*n-2*p)=4*d*p := by ring

theorem opposite {N p M G s S : ℝ}
    (hn : |N| ≤ M) (hp : G ≤ p) (hs : |s| ≤ S) (gap : S*M<2*G) :
    0<s*N+2*p ∧ s*N-2*p<0 := by
  have h := mul_le_mul hs hn (abs_nonneg _) ((abs_nonneg _).trans hs)
  rw [← abs_mul,abs_le] at h
  constructor <;> linarith

theorem close {x y z a b : ℝ} (hx : |x-z| ≤ a) (hy : |y-z| ≤ b) :
    |x-y| ≤ a+b := by
  rw [abs_le] at hx hy ⊢
  constructor <;> linarith

theorem conflict {b u v : ℝ} (hb : 0<b) (hu : b ≤ u) (hv : v ≤ -b) : v<u := by
  linarith

theorem periodic {P x r : ℝ} (hp : 0<P) :
    |P*sin (x/P)-P*sin (r/P)| ≤ |x-r| := by
  rw [← mul_sub,abs_mul,abs_of_pos hp]
  apply (mul_le_mul_of_nonneg_left (abs_sin_sub_sin_le _ _) hp.le).trans
  rw [← sub_div,abs_div,abs_of_pos hp]
  exact le_of_eq (by field_simp)

theorem clockError {x y r s X Y P d e : ℝ} (hp : 0<P) (hx : |x| ≤ X) (hy : |s| ≤ Y)
    (h : |x-r| ≤ d) (k : |y-s| ≤ e) :
    |clock P (x/P) (y/P)-clock P (r/P) (s/P)| ≤ Y*d+X*e := by
  have bound (t : ℝ) : |P*sin (t/P)| ≤ |t| := by
    have j := periodic (x:=t) (r:=0) hp
    simpa using j
  have u := product ((bound x).trans hx) ((bound s).trans hy)
    ((periodic hp).trans h) ((periodic hp).trans k)
  unfold clock
  convert u using 2
  ring

end SaddleLaw
