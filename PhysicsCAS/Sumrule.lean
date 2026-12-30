module

public import PhysicsCAS.Poles
public import Mathlib.Tactic.NoncommRing

/-! A finite-shift test for charged excitations and positive spectral moments. -/
@[expose] public section
noncomputable section
namespace SumRule
open Real Finset Set
set_option maxHeartbeats 2200000

/-- On a common invariant domain, conjugating a kinetic operator shifts
    each momentum by the corresponding Fourier momentum. -/
theorem conjugate {A : Type*} [Ring A] {p u v q : A}
    (uv : u*v=1) (vu : v*u=1) (up : v*p*u = p+q) (down : u*p*v = p-q) :
    v*p^2*u + u*p^2*v - 2*p^2 = 2*q^2 := by
  have a : v*p^2*u=(v*p*u)^2 := by
    rw [sq, sq]
    simp only [mul_assoc]
    rw [← mul_assoc u v,uv,one_mul]
  have b : u*p^2*v=(u*p*v)^2 := by
    rw [sq, sq]
    simp only [mul_assoc]
    rw [← mul_assoc v u,vu,one_mul]
  rw [a,b,up,down]
  noncomm_ring

theorem localTerm {A : Type*} [Ring A] {h u v : A}
    (vu : v*u=1) (c : h*u = u*h) : v*h*u=h := by
  rw [mul_assoc,c,← mul_assoc,vu,one_mul]

theorem gram {n : ℕ} {d w c : Fin n → ℝ} {C : ℝ}
    (h : ∀ i, 0 ≤ d i) (hw : ∀ i, c i ≤ C*w i) :
    ∑ i, c i*d i ≤ C*∑ i, w i*d i := by
  rw [mul_sum]
  simp_rw [← mul_assoc]
  exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hw i) (h i))

/-- Dirac pair ratio. Above threshold b is the speed. -/
theorem ratio {b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t)
    (mass : b^2 = 1-t) :
    1-t ≤ b*(1+t/2) ∧ b*(1+t/2) ≤ 1 := by
  have a : b ≤ 1 := by nlinarith
  constructor
  · nlinarith
  · nlinarith [mul_nonneg (sq_nonneg (1-b)) (by linarith : 0 ≤ 2+b),
               congrArg (fun x => x*b) mass]

/-- A lower bound on the response from the first moment alone. -/
theorem moment {n : ℕ} {w r m : Fin n → ℝ} {z B N u : ℝ}
    (hz : 0 ≤ z) (hz' : 4*z ≤ 1) (hw : ∀ j, 0 ≤ w j)
    (hr : ∀ j, 1 - 4*z*m j ≤ r j)
    (total : N-u ≤ ∑ j, w j) (cost : ∑ j, (m j-1)*w j ≤ B) :
    (1-4*z)*(N-u)-4*z*B ≤ ∑ j, r j*w j := by
  have s : ∑ j, ((1-4*z)*w j - 4*z*((m j-1)*w j)) ≤ ∑ j, r j*w j :=
    sum_le_sum fun i _ => by nlinarith [mul_le_mul_of_nonneg_right (hr i) (hw i)]
  rw [sum_sub_distrib,← mul_sum,← mul_sum] at s
  exact le_trans (sub_le_sub (mul_le_mul_of_nonneg_left total (by linarith))
    (mul_le_mul_of_nonneg_left cost (by positivity))) s

/-- Singular-value weights need only a trace defect and a contraction. -/
theorem trace {n : ℕ} {l r : Fin n → ℝ} {R C : ℝ}
    (hu : ∀ i, 0 ≤ r i) (hv : ∀ i, r i ≤ 1)
    (rt : ∑ i, r i ≤ R) (var : ∑ i, (l i-1)^2 ≤ C) (hc : 0 ≤ C) :
    ∑ i, l i*r i ≤ R + √(C*R) := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => l i-1) r
  have m : ∑ i, r i^2 ≤ R := le_trans
    (sum_le_sum fun i _ => by nlinarith [hu i,hv i]) rt
  have b := h.trans (mul_le_mul var m (sum_nonneg fun _ _ => sq_nonneg _) hc)
  have a := le_sqrt_of_sq_le b
  simp only [sub_mul,one_mul,sum_sub_distrib] at a
  linarith

theorem integerCut {x R C k : ℝ} (hr : 0 ≤ R) (hc : 0 ≤ C)
    (h : x ≤ R + √(C*R)) (a : k < x) (b : k*C < (x-k)^2) :
    k < R := by
  by_contra! z
  have d : x-k ≤ √(C*R) := by linarith
  have s : (x-k)^2 ≤ (√(C*R))^2 := by nlinarith
  rw [Real.sq_sqrt (by positivity)] at s
  nlinarith

theorem penalty {R C t x : ℝ} (hr : 0 ≤ R) (hc : 0 ≤ C)
    (ht : 0 < t) (h : x ≤ R + √(C*R)) :
    x ≤ (1+t)*R+C/(4*t) := by
  have a : √(C*R)-t*R ≤ C/(4*t) := by
    rw [le_div_iff₀ (by positivity : 0 < 4*t)]
    have v := sq_nonneg (√C-2*t*√R)
    rw [Real.sqrt_mul hc]
    nlinarith [Real.sq_sqrt hc, Real.sq_sqrt hr,
      congrArg (fun x => 4*t^2*x) (Real.sq_sqrt hr)]
  linarith

/-- The unknown direct exchange can be eliminated from the two selected
    nonnegative contributions, with a single Young parameter. -/
theorem combine {D P l A B C t : ℝ} (hd : 0 ≤ D) (ht : 0 < t)
    (bound : A-(B+C/(4*t))*D ≤ (1+t)*P)
    (balance : C ≤ 4*t*((1+t)*l-B)) :
    A/(1+t) ≤ l*D+P := by
  have a : C/(4*t) ≤ (1+t)*l-B := by
    rw [div_le_iff₀ (by positivity : 0 < 4*t)]
    linarith
  rw [div_le_iff₀ (by positivity : 0 < 1+t)]
  linarith [mul_le_mul_of_nonneg_right a hd]

theorem kernelTangent {x d : ℝ} (c : ℝ) (hx : 0 ≤ x) (hd : 0 < d) :
    2*c*x - c^2*x*d ≤ x/d := by
  rw [le_div_iff₀ hd]
  nlinarith [mul_nonneg hx (sq_nonneg (1-c*d))]

theorem kernelValue {s : ℝ} (hs : 0 < s) :
    let c := 5/(2*(1+s))
    2*c/12 - c^2*(1+s)/30 = 5/(24*(1+s)) := by
  dsimp
  field_simp
  ring

theorem reciprocal {z : ℝ} (hz : 0 < z) : 1-z ≤ 1/(1+z) := by
  rw [le_div_iff₀ (by positivity : 0 < 1+z)]
  nlinarith [sq_nonneg z]

theorem primitive {a b : ℝ} {f g p q : ℝ → ℝ} (h : a < b)
    (df : ∀ x ∈ Icc a b, HasDerivAt f (g x) x)
    (dp : ∀ x, HasDerivAt p (q x) x)
    (lo : ∀ x ∈ Ioo a b, q x ≤ g x) : p b - p a ≤ f b - f a := by
  obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope (fun x => f x-p x) (fun x => g x-q x) h
    (fun x hx => ((df x hx).sub (dp x)).continuousAt.continuousWithinAt)
    (fun x hx => (df x (Ioo_subset_Icc_self hx)).sub (dp x))
  have t := sub_nonneg.mpr (lo u hu)
  rw [e,le_div_iff₀ (sub_pos.mpr h)] at t
  linarith

/-- The same kernel occurs in the vector vertex and in the positive
    dispersive contribution. Its primitive need only be specified on [0,1]. -/
theorem kernel {s : ℝ} {K : ℝ → ℝ} (hs : 0 < s)
    (df : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt K (x^2*(1-x)/(x^2+s*(1-x))) x) :
    5/(24*(1+s)) ≤ K 1 - K 0 := by
  let c := 5/(2*(1+s))
  let P (x : ℝ) := 2*c*(x^3/3-x^4/4) -
    c^2*(x^5/5-x^6/6+s*(x^3/3-x^4/2+x^5/5))
  let Q (x : ℝ) := 2*c*(x^2*(1-x)) - c^2*(x^2*(1-x))*(x^2+s*(1-x))
  have dp (x : ℝ) : HasDerivAt P (Q x) x := by
    have h := hasDerivAt_id' x
    have a := (h.pow 3).div_const 3
    have b := (h.pow 4).div_const 4
    have d := (h.pow 5).div_const 5
    have e := (h.pow 6).div_const 6
    have k := (h.pow 4).div_const 2
    unfold P Q
    convert ((a.sub b).const_mul (2*c)).sub
      (((d.sub e).add (((a.sub k).add d).const_mul s)).const_mul (c^2)) using 1
    norm_num
    ring
  have le := primitive (by norm_num : (0:ℝ)<1) df dp (fun x hx =>
    kernelTangent c (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hx.2.le))
      (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hs (sub_pos.mpr hx.2))))
  have eq : P 1-P 0 = 2*c/12-c^2*(1+s)/30 := by unfold P; ring
  rw [eq] at le
  exact (kernelValue hs).symm.le.trans le

theorem band {a b A B : ℝ} {f g : ℝ → ℝ} (h : a < b)
    (df : ∀ x ∈ Icc a b, HasDerivAt f (g x) x)
    (lo : ∀ x ∈ Ioo a b, (1-x)*(A-B*x) ≤ g x) :
    A*(b-a-(b^2-a^2)/2)-B*((b^2-a^2)/2-(b^3-a^3)/3) ≤ f b-f a := by
  let p (x : ℝ) := A*(x-x^2/2)-B*(x^2/2-x^3/3)
  have hp (x : ℝ) : HasDerivAt p ((1-x)*(A-B*x)) x := by
    have q := hasDerivAt_id' x
    have t := (q.pow 2).div_const 2
    unfold p
    convert ((q.sub t).const_mul A).sub
      ((t.sub ((q.pow 3).div_const 3)).const_mul B) using 1
    norm_num
    ring
  have v := primitive h df hp lo
  unfold p at v
  linarith
end SumRule
