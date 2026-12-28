module

public import PhysicsCAS.Torus
public import PhysicsCAS.Vacuum

/-! Algebraic and analytic bounds for toroidal one-loop curvature. -/
@[expose] public section
noncomputable section
namespace CasimirLaw

open Real Finset
set_option maxHeartbeats 1700000

/-- Bound the derivative loss when the angular bandwidth grows linearly
with Taylor degree. The radius of convergence is supplied separately. -/
theorem degree {x : ℝ} (x0 : 0 ≤ x) (small : 4*x ≤ 1)
    {d : ℕ} (pos : 1 ≤ d) (j : ℕ) :
    (d+j:ℝ)^2 * x^j ≤ (d:ℝ)^2 := by
  have hd : (1:ℝ) ≤ d := by exact_mod_cast pos
  induction j with
  | zero => simp
  | succ j ih =>
    have h : (d+(j:ℝ)+1)^2 ≤ 4*(d+(j:ℝ))^2 := by
      have a : 0 ≤ (j:ℝ) := by positivity
      nlinarith
    have z : 0 ≤ x^j := by positivity
    push_cast
    rw [← add_assoc, pow_succ]
    calc
      _ ≤ 4*(d+(j:ℝ))^2*(x^j*x) := mul_le_mul_of_nonneg_right h (by positivity)
      _ = ((d+(j:ℝ))^2*x^j)*(4*x) := by ring
      _ ≤ (d+(j:ℝ))^2*x^j := mul_le_of_le_one_right (by positivity) small
      _ ≤ _ := ih

theorem majorant {x : ℝ} (hx : 0 ≤ x) (h : 4*x ≤ 1)
    {d : ℕ} (pos : 1 ≤ d) {w : ℕ → ℝ} (hw : ∀ i, 0 ≤ w i)
    {A : ℝ} (total : HasSum w A)
    {f : ℕ → ℝ} {F : ℝ} (curv : HasSum f F)
    (bound : ∀ j, |f j| ≤ w j * ((d+(j:ℝ))^2*x^j)) :
    |F| ≤ A*(d:ℝ)^2 := by
  have step : ∀ j, |f j| ≤ w j*(d:ℝ)^2 := fun j =>
    (bound j).trans (mul_le_mul_of_nonneg_left (degree hx h pos j) (hw j))
  apply abs_le.mpr
  constructor
  · exact hasSum_le (fun j => (abs_le.mp (step j)).1) (total.mul_right _).neg curv
  · exact hasSum_le (fun j => (abs_le.mp (step j)).2) curv (total.mul_right _)

/-- Discrete integration by parts. The ratio of consecutive radii is x. -/
theorem powers {x : ℝ} (a : 0 ≤ x) (b : x ≤ 1) (n : ℕ) :
    4*(1-x^(n+4)) ≤ (n+4:ℝ)*(1-x^4) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n+1+4=n+4+1 by omega, pow_succ]
    push_cast
    have h : x^(n+4) ≤ x^3 := pow_le_pow_of_le_one a b (by omega)
    have h1 : x^3 ≤ x^2 := pow_le_pow_of_le_one a b (by omega)
    have h2 : x^2 ≤ x := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right
      (show 4*x^(n+4) ≤ 1+x+x^2+x^3 by linarith) (sub_nonneg.mpr b)
    linarith

theorem shellStep {a b C N : ℝ} (ha : 0 < a) (hab : a ≤ b) {n : ℕ}
    (bound : N ≤ C*a^n) (hc : 0 ≤ C) :
    N*((a^(n+4))⁻¹-(b^(n+4))⁻¹) ≤ C*((n:ℝ)+4)/4 * ((a^4)⁻¹-(b^4)⁻¹) := by
  have hb := lt_of_lt_of_le ha hab
  have h := powers (show 0 ≤ a/b by positivity) ((div_le_one hb).mpr hab) n
  have hpos : 0 ≤ (a^(n+4))⁻¹-(b^(n+4))⁻¹ := by
    rw [← one_div, ← one_div]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ ha.le hab _))
  apply le_trans (mul_le_mul_of_nonneg_right bound hpos)
  have z := mul_le_mul_of_nonneg_left h (show 0 ≤ C/(4*a^4) by positivity)
  rw [div_pow,div_pow] at z
  simp only [pow_add] at z ⊢
  field_simp at z ⊢
  linarith

theorem shells {N f g : ℕ → ℝ} (zero : N 0=0)
    (step : ∀ j, N j*(f j-f (j+1)) ≤ g j-g (j+1))
    (last : ∀ j, N j*f j ≤ g j) (m : ℕ) :
    ∑ j ∈ range m, (N (j+1)-N j)*f (j+1) ≤ g 0 := by
  have aux (k : ℕ) : ∑ j ∈ range k, (N (j+1)-N j)*f (j+1) ≤ g 0-g k+N k*f k := by
    induction k with
    | zero => simp [zero]
    | succ k ih =>
      rw [sum_range_succ]
      linarith [step k]
  exact (aux m).trans (by linarith [last m])

theorem lattice {n : ℕ} {C : ℝ} (hc : 0 ≤ C) (N a : ℕ → ℝ) (zero : N 0=0)
    (pos : ∀ j, 0 < a j) (grow : ∀ j, a j ≤ a (j+1))
    (count : ∀ j, N j ≤ C*(a j)^n) (m : ℕ) :
    ∑ j ∈ range m, (N (j+1)-N j)*((a (j+1))^(n+4))⁻¹ ≤
      C*((n:ℝ)+4)/4*((a 0)^4)⁻¹ := by
  apply shells (N:=N) (f:=fun j => ((a j)^(n+4))⁻¹)
    (g:=fun j => C*((n:ℝ)+4)/4*((a j)^4)⁻¹) zero _ _ m
  · intro j
    rw [← mul_sub]
    exact shellStep (pos j) (grow j) (count j) hc
  · intro j
    have h:=pos j
    have z:=count j
    simp only [pow_add]
    field_simp
    nlinarith [show 0 ≤ C*(n:ℝ)*(a j)^n by positivity]

theorem sumAngle (x y : ℝ) : |sin (x+y)| ≤ |sin x| + |sin y| := by
  rw [sin_add]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
    (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))

theorem sineNat (x : ℝ) (n : ℕ) : |sin (n*x)| ≤ n * |sin x| := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    rw [add_mul,add_mul,one_mul,one_mul]
    exact (sumAngle _ _).trans (add_le_add_left ih _)

theorem sineInt (x : ℝ) (n : ℤ) : |sin (n*x)| ≤ |(n:ℝ)| * |sin x| := by
  cases n with
  | ofNat n => simpa using sineNat x n
  | negSucc n =>
    rw [Int.cast_negSucc,neg_mul,sin_neg,abs_neg,abs_neg,
      abs_of_nonneg (show (0:ℝ) ≤ ((n+1:ℕ):ℝ) by positivity)]
    exact sineNat x (n+1)

/-- An individual Fourier gradient tested against the two principal sines. -/
theorem mode (x y c : ℝ) (m n : ℤ) :
    c * (((m:ℝ)*sin x+n*sin y) * sin (m*x+n*y)) ≤
      |c| *((m:ℝ)^2+(n:ℝ)^2) * (sin x^2+sin y^2) := by
  have a : |(m:ℝ)*sin x+n*sin y| ≤ |(m:ℝ)| *|sin x|+|(n:ℝ)| *|sin y| := by
    simpa [abs_mul] using abs_add_le ((m:ℝ)*sin x) (n*sin y)
  have b := (sumAngle (m*x) (n*y)).trans (add_le_add (sineInt x m) (sineInt y n))
  apply le_trans (le_abs_self _)
  rw [abs_mul,abs_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg c)
  apply le_trans (mul_le_mul a b (abs_nonneg _) (by positivity))
  rw [← sq]
  have h : (|(m:ℝ)| *|sin x|+|(n:ℝ)| *|sin y|)^2 +
      (|(m:ℝ)| *|sin y|-|(n:ℝ)| *|sin x|)^2 =
      (|(m:ℝ)|^2+|(n:ℝ)|^2)*(|sin x|^2+|sin y|^2) := by ring
  simp only [sq_abs] at h
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) h.le

theorem index {e : ℝ} (h : e^2=1) (m n : ℝ) :
    (2*m+n)^2+(-e*m+2*e*n)^2=5*(m^2+n^2) := by
  linear_combination (m-2*n)^2 * h

/-- The phase test includes an infinite absolutely controlled remainder.
The Fourier representation of the projected gradient is a hypothesis. -/
theorem phases {ι : Type*} (m n : ι → ℤ) (c : ι → ℝ)
    {x y A B E : ℝ} (ha : E < 5*A) (hb : E < 5*B)
    (critical : HasSum (fun i => c i * (((m i:ℝ)*sin x+n i*sin y)*sin (m i*x+n i*y)))
      (A*sin x^2+B*sin y^2))
    {T : ℝ} (total : HasSum (fun i => |c i| *((m i:ℝ)^2+(n i:ℝ)^2)) T)
    (remaining : 5*T ≤ E) : sin x=0 ∧ sin y=0 := by
  have step := hasSum_le (fun i => mode x y (c i) (m i) (n i)) critical
    (total.mul_right (sin x^2 + sin y^2))
  have f : T < A := by linarith
  have g : T < B := by linarith
  have a := mul_le_mul_of_nonneg_right f.le (sq_nonneg (sin x))
  have b := mul_le_mul_of_nonneg_right g.le (sq_nonneg (sin y))
  constructor
  · by_contra h
    linarith [mul_lt_mul_of_pos_right f (sq_pos_of_ne_zero h)]
  · by_contra h
    linarith [mul_lt_mul_of_pos_right g (sq_pos_of_ne_zero h)]

theorem roots (m n : ℤ) (h : (m+2*n)%5=0) :
    ∃ i j : ℤ, m=2*i+j ∧ n= -i+2*j := by
  exact ⟨(2*m-n)/5,(m+2*n)/5, by omega, by omega⟩

theorem parity (m n : ℤ) :
    ∃ a b i : ℤ, (a=0 ∨ a=1) ∧ (b=0 ∨ b=1) ∧
      (2*m+n-5*a-2*i)%10=0 ∧ (-m+2*n-5*b-4*i)%10=0 := by
  refine ⟨n%2,m%2,(2*m+n-5*(n%2))/2,?_,?_,?_,?_⟩ <;> omega

theorem diagonal (a b c : ℝ) :
    (a+2*b+c)*(a-2*b+c) - (c-a)^2 = 4*(a*c-b^2) := by ring

theorem mixed {a b c p q r : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hp : 0 ≤ p) (hr : 0 ≤ r)
    (hv : b^2 ≤ a*c) (hw : q^2 ≤ p*r) :
    0 ≤ a*r+c*p-2*b*q := by
  have h := mul_le_mul hv hw (sq_nonneg _) (mul_nonneg ha hc)
  have k : (2*b*q)^2 ≤ (a*r+c*p)^2 := by
    linarith [sq_nonneg (a*r-c*p)]
  have h0 : 0 ≤ a*r+c*p := by positivity
  nlinarith

theorem determinant {a b c p q r t : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hp : 0 ≤ p) (hr : 0 ≤ r) (ht : 0 ≤ t)
    (hv : b^2 ≤ a*c) (hw : q^2 ≤ p*r) :
    t^2*(p*r-q^2) ≤ (a+t*p)*(c+t*r)-(b+t*q)^2 := by
  linarith [mul_nonneg ht (mixed ha hc hp hr hv hw)]

theorem clockCap {A C a c p r t R L g d β : ℝ}
    (aa : A=a+t*p) (cc : C=c+t*r) (ht : 0 ≤ t) (hb : 1 ≤ β)
    (ref : |a-c| ≤ R) (gap : |p-r| ≤ g)
    (det : t^2*d ≤ L) (screen : 4*L*(β^2-1) ≤ (A-C)^2)
    {m : ℝ} (margin : (m+g)^2 ≤ 4*d*(β^2-1)) : t*m ≤ R := by
  have h : |A-C| ≤ R+t*g := by
    rw [aa, cc, show a+t*p-(c+t*r)=a-c+t*(p-r) by ring]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_of_nonneg ht]
    exact add_le_add ref (mul_le_mul_of_nonneg_left gap ht)
  have b0 : 0 ≤ β^2-1 := by nlinarith
  have v : (t*(m+g))^2 ≤ (A-C)^2 := by
    linarith [mul_le_mul_of_nonneg_left margin (sq_nonneg t),
      mul_le_mul_of_nonneg_right det b0]
  have hh : t*(m+g) ≤ |A-C| := by
    nlinarith [abs_nonneg (A-C), sq_abs (A-C)]
  linarith

theorem stableCap {x y r t u a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ht : 0 ≤ t) (ha : a ≤ r) (hb : u ≤ b)
    (pos : 0 < a*x-t*b*y) : t*u*y < r*x := by
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb hy.le) ht
  linarith [mul_le_mul_of_nonneg_right ha hx.le]

theorem passes {a b c β : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hb : 1 ≤ β)
    (h : 4*β^2*c ≤ a) : 4*(a*c-b^2)*(β^2-1) ≤ (a-c)^2 := by
  have h1 : 0 ≤ β^2-1 := by nlinarith
  linarith [mul_le_mul_of_nonneg_left h ha, mul_nonneg (sq_nonneg b) h1,
    sq_nonneg c, mul_nonneg ha hc]

theorem radius {x e z : ℝ} {n : ℕ} (he : x ≤ e) (hs : e < 2)
    (u : 1 ≤ z^2*(2-e)^(n+4)) :
    1 ≤ z^2*(2-x)^(n+4) :=
  le_trans u (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith) (by linarith) _) (sq_nonneg z))

theorem addErrors {x y z lo hi a b : ℝ}
    (hx : lo ≤ x) (hy : x ≤ hi) (hz : |y| ≤ a) (hw : |z| ≤ b) :
    lo-(a+b) ≤ x+y+z ∧ x+y+z ≤ hi+(a+b) := by
  obtain ⟨_,_⟩:=abs_le.mp hz
  obtain ⟨_,_⟩:=abs_le.mp hw
  constructor <;> linarith

end CasimirLaw
