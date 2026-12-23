module

public import PhysicsCAS.Uplift

/-! Local variational data and characteristic speed tests. -/
@[expose] public section
noncomputable section
namespace Extend

set_option maxHeartbeats 2500000

/-- A density correction quadratic in a vanishing relation leaves the first jet
unchanged. Its next derivative measures the transverse direction. -/
theorem invisible (p dp ddp c : ℝ) (h : p = 0) :
    c*p^2/2 = 0 ∧ c*p*dp = 0 ∧ c*(dp^2+p*ddp)=c*dp^2 := by
  subst p
  simp

/-- On the radial path the two first-derivative conditions fix the combination
of the electric Hessian and the magnetic stiffness. -/
theorem tangent {w j v A U t : ℝ} (electric : w*(A+t)+v = 1)
    (magnetic : -v*(A+t)+j = U-A-t) : j+w*(A+t)^2=U := by
  linear_combination (A+t)*electric + magnetic

theorem charges {a k d c A U : ℝ}
    (constant : a*d+2*c=0) (flux : a*d*(U-A)-k*d^2-2*c*A=0) (hd : d ≠ 0) :
    k*d=a*U ∧ c= -a*d/2 := by
  constructor
  · apply mul_left_cancel₀ hd
    linear_combination -flux - A*constant
  · linarith

/-- An open strip of parameters is needed on the entire exterior.
A nonzero electric twist makes the sum budget strict. -/
theorem margin {A U tc th k : ℝ} (budget : A+U=6-3*k^2) (hk : k ≠ 0)
    (electric : tc ≤ A) (magnetic : A-U ≤ th) : 2*tc-th < 6 := by
  linarith [sq_pos_of_ne_zero hk]

theorem evenObstruction {A b p : ℝ} (h : A*b^2=1) (g : 2*0*p=b) : False := by
  have hb : b=0 := by linarith
  rw [hb] at h
  norm_num at h

def stiffness (A U c t : ℝ) := U*t-c*(A+t)^2

/-- It suffices to test both ends of the outward-rounded interval. -/
theorem interval {A U c lo hi t : ℝ} (hc : 0 ≤ c) (hl : lo < hi)
    (p : 0 < stiffness A U c lo) (q : 0 < stiffness A U c hi)
    (h1 : lo ≤ t) (h2 : t ≤ hi) : 0 < stiffness A U c t := by
  have p1 := mul_nonneg (sub_nonneg.mpr h2) p.le
  have p2 := mul_nonneg (sub_nonneg.mpr h1) q.le
  have h3 : 0 < (hi-t)*stiffness A U c lo + (t-lo)*stiffness A U c hi := by
    rcases h1.eq_or_lt with he|ht
    · exact add_pos_of_pos_of_nonneg (mul_pos (by linarith) p) p2
    · exact add_pos_of_nonneg_of_pos p1 (mul_pos (by linarith) q)
  have h4 := mul_nonneg (mul_nonneg (mul_nonneg hc (sub_nonneg.mpr h1))
    (sub_nonneg.mpr h2)) (sub_nonneg.mpr hl.le)
  apply pos_of_mul_pos_right _ (sub_nonneg.mpr hl.le)
  unfold stiffness at *
  linarith

/-- At the simple cosmological horizon t = 6 lambda / (q x^4) exceeds 2. -/
theorem horizon {q l x : ℝ} (hx : 0 < x) (small : 3*x < 2)
    (up : 0 < 1-3*x+2*q*x^2) (root : x^2-2*x^3+q*x^4-l=0) :
    2*q*x^4 < 6*l := by
  have h := mul_pos (sq_pos_of_pos hx)
    (show 0 < 3-6*x+2*q*x^2 by linarith)
  linarith

theorem gap {A U t : ℝ} (ht : 2 < t) (hr : t < A)
    (hu : 0 < U) (budget : A+U ≤ 6) :
    8*U*(A-t) < (A+t)^2 := by
  have k := mul_le_mul_of_nonneg_right budget (sub_nonneg.mpr hr.le)
  have g := mul_pos hu (sub_pos.mpr ht)
  have u := mul_pos (sub_pos.mpr ht) (show 0 < 2*A+t+2 by linarith)
  nlinarith [sq_nonneg (3*A-10), mul_nonneg (sub_nonneg.mpr budget) (sub_nonneg.mpr ht.le)]

/-- No choice of the transverse second derivative can keep the fibre cone
inside the metric cone and preserve nonnegative angular stiffness. -/
theorem fast {A U t w j speed2 : ℝ} (ht : 2 < t) (hr : t < A)
    (hu : 0 < U) (budget : A+U ≤ 6) (hw : 0 < w) (hj : 0 ≤ j)
    (path : j+w*(A+t)^2=U) (dispersion : speed2*(A-t)*w=1) : 8 < speed2 := by
  have h := mul_lt_mul_of_pos_left (gap ht hr hu budget) hw
  apply lt_of_mul_lt_mul_right _ hu.le
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ (A-t)*w from
    mul_nonneg (sub_nonneg.mpr hr.le) hw.le)
  linarith [congrArg (fun z : ℝ => U*z) dispersion]

theorem angular {w c j z mix : ℝ} (h : (w*z-c)*(c*z-j)-mix^2*z=0) :
    w*c*z^2-(w*j+c^2+mix^2)*z+c*j=0 := by linear_combination h

end Extend
