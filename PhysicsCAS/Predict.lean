module

public import PhysicsCAS.Mixing
public import PhysicsCAS.Relay

/-! Conditional bounds for observations of a common signal by different clocks. -/

@[expose] public section
noncomputable section
namespace PredictLaw

/-- A free level removes exactly one inequality between two observations. -/
theorem change {x y d : ℝ} :
    y-x ≤ d ↔ ∃ b : ℝ, 0 ≤ b+x ∧ b+y ≤ d := by
  constructor
  · intro h
    exact ⟨-x, by linarith, by linarith⟩
  · rintro ⟨b,h,g⟩
    linarith

/-- A contrast of two rows remains necessary for a receiver of either sign. -/
theorem observed {i j a x y u v e f k c : ℝ}
    (hi : RelayLaw.Gate i u e k (a+c*x))
    (hj : RelayLaw.Gate j v f k (a+c*y)) :
    (i-j-e-f)+c*(y-x) ≤ k*(u+v) := by
  linarith only [RelayLaw.lower hi hj]

theorem midpoint {w y a v x d : ℝ} (hw : w*y ≤ w*(a+v))
    (h : |v-x| ≤ d) :
    w*y-|w| *d ≤ w*(a+x) := by
  have hv : w*(v-x) ≤ |w| *d := calc
    _ ≤ |w*(v-x)| := le_abs_self _
    _ = |w| *|v-x| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left h (abs_nonneg _)
  linarith only [hw,hv]

theorem bisect {t m r : ℝ} (h : |t-m| ≤ r) :
    |t-(m-r/2)| ≤ r/2 ∨ |t-(m+r/2)| ≤ r/2 := by
  rcases abs_le.mp h with ⟨a,b⟩
  rcases le_total t m with h|h
  · left
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · right
    exact abs_le.mpr ⟨by linarith,by linarith⟩

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- After removing a common shift every group offset is in [0,J]. -/
theorem offsets {w δ : ι → ℝ} {J : ℝ} (h : ∀ i, 0 ≤ δ i ∧ δ i ≤ J) :
    (∑ i, w i*δ i) ≤ (∑ i, max (w i) 0)*J := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul (le_max_left _ _) (h i).2 (h i).1 (le_max_right _ _)

/-- Source weights cancel an arbitrary affine function, receiver weights
cancel their own constant. Their sum need not cancel the receiver time. -/
theorem contrast {w t x y g : ι → ℝ} {v z h : κ → ℝ} {a d b J : ℝ}
    (ha : ∑ i, w i = 0) (hd : ∑ i, w i*t i = 0) (hb : ∑ j, v j = 0)
    (src : ∀ i, y i ≤ w i*(a+d*t i+x i+g i))
    (rec : ∀ j, h j ≤ v j*(b+z j))
    (loss : (∑ i, w i*g i) ≤ J) :
    (∑ i, y i)+(∑ j, h j)-J ≤ (∑ i, w i*x i)+(∑ j, v j*z j) := by
  have S := Finset.sum_le_sum (s := Finset.univ) (fun i _ => src i)
  have R := Finset.sum_le_sum (s := Finset.univ) (fun j _ => rec j)
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ha, hb, zero_mul, zero_add] at S R
  have eq : (∑ i, w i*(d*t i)) = 0 := by
    simp_rw [mul_left_comm (w _) d, ← Finset.mul_sum, hd, mul_zero]
  linarith only [S,R,loss,eq]

/-- Along a list of oriented rays there is a pair on opposite sides. -/
theorem bracket (f : ℕ → ℝ) (n : ℕ) (h : 0 ≤ f 0) (g : f (n+1) ≤ 0) :
    ∃ i ≤ n, 0 ≤ f i ∧ f (i+1) ≤ 0 := by
  induction n with
  | zero => exact ⟨0,le_rfl,h,g⟩
  | succ n ih =>
    rcases le_total 0 (f (n+1)) with a|a
    · exact ⟨n+1,le_rfl,a,g⟩
    obtain ⟨j,hj,s,t⟩ := ih a
    exact ⟨j,Nat.le_succ_of_le hj,s,t⟩

/-- A point of the unit disk in the cone of two clockwise rays on the
same unit tangent lies in their triangle with the origin. -/
theorem triangle {p q r s a b x y : ℝ} (det : 0 < q*r-p*s)
    (unit : a^2+b^2=1) (hp : a*p+b*q=1) (hr : a*r+b*s=1)
    (hx : 0 ≤ x*q-y*p) (hy : x*s-y*r ≤ 0) (disk : x^2+y^2 ≤ 1) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ A+B ≤ 1 ∧ x=A*p+B*r ∧ y=A*q+B*s := by
  let A := (y*r-x*s)/(q*r-p*s)
  let B := (x*q-y*p)/(q*r-p*s)
  have ex : x=A*p+B*r := by
    unfold A B
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,eq_div_iff det.ne']
    ring
  have ey : y=A*q+B*s := by
    unfold A B
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,eq_div_iff det.ne']
    ring
  refine ⟨A,B,div_nonneg (by linarith) det.le,div_nonneg hx det.le,?_,ex,ey⟩
  have bound := MixingLaw.disk (x := a) (y := b) disk
  rw [unit,Real.sqrt_one] at bound
  rw [ex,ey] at bound
  linarith only [bound, congrArg (A * ·) hp, congrArg (B * ·) hr]

/-- The contrast may be different in every angular sector. -/
theorem cover {n : ℕ} {p q a b : ℕ → ℝ}
    (first : p 0 = -1 ∧ q 0 = 0) (last : p (n+1) = 1 ∧ q (n+1) = 0)
    (order : ∀ i ≤ n, 0 < q i*p (i+1)-p i*q (i+1))
    (edge : ∀ i ≤ n, a i^2+b i^2=1 ∧ a i*p i+b i*q i=1 ∧
      a i*p (i+1)+b i*q (i+1)=1)
    {x y : ℝ} (hy : 0 ≤ y) (hd : x^2+y^2 ≤ 1) :
    ∃ i ≤ n, ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ A+B ≤ 1 ∧
      x=A*p i+B*p (i+1) ∧ y=A*q i+B*q (i+1) := by
  obtain ⟨i,hi,h,g⟩ := bracket (fun j => x*q j-y*p j) n
    (by simp [first.1,first.2,hy]) (by simp [last.1,last.2,hy])
  obtain ⟨e,f,k⟩ := edge i hi
  exact ⟨i,hi,triangle (order i hi) e f k h g hd⟩

theorem affine {A B p q r s x y u v l : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : A+B ≤ 1)
    (hx : x=A*p+B*r) (hy : y=A*q+B*s)
    (ho : 0 < l) (hp : p*u+q*v < l) (hr : r*u+s*v < l) :
    x*u+y*v < l := by
  rw [hx,hy]
  rcases ha.eq_or_lt with h|h
  · rw [←h] at hc ⊢
    rcases hb.eq_or_lt with g|g
    · rw [←g]
      simpa using ho
    linarith only [mul_lt_mul_of_pos_left hr g,mul_le_mul_of_nonneg_right hc ho.le]
  · linarith only [mul_lt_mul_of_pos_left hp h,mul_le_mul_of_nonneg_left hr.le hb,
      mul_le_mul_of_nonneg_right hc ho.le]

end PredictLaw
