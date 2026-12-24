module

public import PhysicsCAS.Power

/-! Kinematic identities and obstructions for four-point Ward completion. -/
@[expose] public section
noncomputable section
namespace Amplitude

/-- The two primitive contractions of single polarization degree. -/
theorem product (s u a b c d w : ℝ) :
    ((s+u)*a+s*b)*((s+u)*c+u*d) =
    (s+u)*((s+u)*a*c+u*a*d+s*b*c-s*u*w)-s*u*(-(s+u)*w-b*d) := by ring

/-- From two helicity responses at distinct mass squares, recover both mixed coefficients. -/
theorem distinguish {x y m n : ℝ} (hne : m ≠ n)
    (hm : 2*y=m*x) (hn : 2*y=n*x) : x = 0 ∧ y = 0 := by
  have e : (m-n)*x = 0 := by linear_combination hn - hm
  have h := (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hne)
  exact ⟨h, by linear_combination hm/2 + m*h/2⟩

/-- After the pure K^h term is removed there are h powers of the mass square. -/
theorem recover {h : ℕ} (hh : 0 < h) (v : Fin h → ℝ) {m : Fin h → ℝ}
    (inj : Function.Injective m)
    (observed : ∀ i, ∑ j : Fin h, v j * (m i)^j.val = 0) :
    ∀ j, v j = 0 := by
  classical
  have hz : Polynomial.ofFn h v = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ inj
    · intro i
      rw [Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum]
      simpa only [Polynomial.eval_monomial] using observed i
    · rw [Fintype.card_fin]
      exact Polynomial.ofFn_natDegree_lt hh v
  intro j
  have e := Polynomial.ofFn_coeff_eq_val_of_lt v j.isLt
  rw [hz, Polynomial.coeff_zero] at e
  exact e.symm

theorem discriminant (a b c d : ℝ) :
    (a*d+b*c)^2-4*(a*c)*(b*d)=(a*d-b*c)^2 := by ring

/-- Generic scalar pole normalisation times a hidden contact of strength r.
At u=1 the putative square discriminant has a simple zero at s=0. -/
theorem simpleZero (m r : ℝ) (hne : m*r ≠ 0) (f : ℝ → ℝ) (hf : DifferentiableAt ℝ f 0)
    (ident : ∀ s : ℝ, (f s)^2 = (-s*(s+1)*r)*(-s*(s+1)*r+2*m)) : False := by
  have f0 : f 0 = 0 := by
    have eq := ident 0
    simp only [neg_zero, zero_mul] at eq
    exact (sq_eq_zero_iff.mp eq)
  have h₁ := hf.hasDerivAt.mul hf.hasDerivAt
  have g := (((hasDerivAt_id' (0:ℝ)).neg.mul
    ((hasDerivAt_id' (0:ℝ)).add_const 1)).mul_const r)
  have h₂ := g.mul (g.add_const (2*m))
  have eq : (fun y => f y * f y) = fun s => (-s*(s+1)*r)*(-s*(s+1)*r+2*m) := by
    funext y
    simpa only [sq] using ident y
  change HasDerivAt (fun y => f y * f y) _ 0 at h₁
  rw [eq] at h₁
  have bad := h₁.unique h₂
  rw [f0] at bad
  simp only [Pi.neg_apply, Pi.mul_apply] at bad
  apply hne
  linear_combination bad/2

/-- A nonzero contact r F(K + m F / 2) cannot have two universal regular factors.
Restriction to the line u=1 is justified for polynomial identities. -/
theorem noPair (m r : ℝ) (hne : m*r ≠ 0) (a b c d : ℝ → ℝ)
    (reg : DifferentiableAt ℝ (fun s => a s*d s-b s*c s) 0)
    (agree : ∀ s : ℝ, a s*c s = 1 ∧ a s*d s+b s*c s = s*(s+1)*r ∧
        b s*d s = s*(s+1)*r*m/2) : False := by
  apply simpleZero m r hne _ reg
  intro s
  rcases agree s with ⟨hx,hy,hz⟩
  rw [← discriminant, hx, hy, hz]
  ring

/-- A product of normalized photon factors has an F^2 coefficient divisible by
(su)^2. After cancelling su, its restriction to s=0 must vanish. -/
theorem removeFF {a b c : ℝ} (h : ∀ u : ℝ, a-u*b+u^2*c=0) :
    a=0 ∧ b=0 ∧ c=0 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using h 0
  · linear_combination (h (-1) - h 1)/2
  · linear_combination (h (-1) + h 1)/2 - h 0

theorem invisible (m F K : ℝ) (hg : F*(2*K+m*F)=0) : F*K+m/2*F^2=0 := by
  linear_combination hg/2

/-- Any common function of t cancels from a pair at equal transfer. -/
theorem contrast (x m n t u : ℝ) :
    (u - 2*n*t^2*x) - (u - 2*m*t^2*x) = 2*(m-n)*t^2*x := by ring

end Amplitude
