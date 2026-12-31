module

public import PhysicsCAS.FluxResponse

/-! Necessary conditions on the electric flux at local minima.
No nonsingularity assumption on the Hessian. -/
@[expose] public section
noncomputable section
namespace FluxBalance
open ScaleOrbit Dilation Real
set_option maxHeartbeats 1600000

theorem radialCost {z : Terms} (hm : OrbitMin z) : 21*z.energy ≤ z.C := by
  have h : IsLocalMin (z.orbit 1 1) 1 :=
    IsLocalMin.comp_continuous (g:=fun u : ℝ => (1,1,u)) (b:=1) hm (by fun_prop)
  have h' : IsLocalMin (z.orbit 1 1 ∘ exp) 0 :=
    IsLocalMin.comp_continuous (by rwa [exp_zero]) continuous_exp.continuousAt
  have eq : z.orbit 1 1 ∘ exp = PowerTest.profile 6 7 0 8 (radialA z) (radialB z)
      0 z.C (PowerTest.power 0 0) := by
    rw [radial]
    funext t
    simp only [Function.comp_apply,PowerTest.profile,PowerTest.power]
    have e (n : ℕ) : exp (n*t) = exp t ^ n := exp_natCast_mul n t
    have u := e 6
    have v := e 7
    have w := e 8
    norm_num at u v w
    rw [u,v,w]
    ring
  rw [eq] at h'
  have h₁ := PowerTest.extra _ _ _ _ _ _ _ _ _ _ h'
  unfold PowerTest.residue at h₁
  unfold Terms.energy
  rw [radial]
  linarith

variable {s : State}

theorem pressure (h : Valid s) (hm : Well s) :
    83*s.T^2/180 + s.terms.B < s.pressure := by
  have hs := balanced h (fixed hm)
  have hd := radialCost hm.1
  have hr := (balances hs.1).2.1
  change 21*s.E ≤ s.T^2/4 at hd
  change ((s.a-s.l)^2+s.l^2*s.w^2)/4 + s.H = s.T^2/4+7*s.E at hr
  have e := defect hs
  linarith [mixed h hs,split hs,sq_nonneg (s.a-s.l),h.2.2.1]

theorem signs (h : Valid s) (hm : Well s) :
    0 < s.G*s.T ∧ s.G ≠ 0 ∧ s.T ≠ 0 := by
  have p : 0 < s.pressure := by
    linarith [pressure h hm,sq_nonneg s.T,(domain h).2.2.2.2.1]
  unfold State.pressure at p
  have pos : 0 < s.G*s.T := pos_of_mul_pos_right (by
    rw [← mul_assoc]
    linarith) h.2.2.2.le
  exact ⟨pos,left_ne_zero_of_mul pos.ne',right_ne_zero_of_mul pos.ne'⟩

end FluxBalance
