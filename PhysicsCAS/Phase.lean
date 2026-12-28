module

public import PhysicsCAS.Drift

/-! A projection with a slowly varying factor and exact amplitude contradictions. -/
@[expose] public section
noncomputable section
namespace PhaseLaw
open Real Set
set_option maxHeartbeats 2000000

theorem tube {t q : ℝ} (hp : q ≤ 1)
    (chord : t^2 ≤ 5*q/2) (energy : t^2*(1-t^2/12) ≤ q) :
    t^2 ≤ q/(1-q/10) := by
  have h : t^2 ≤ 24*q/19 := by
    linarith [mul_le_mul_of_nonneg_right (show t^2 ≤ 5/2 by linarith) (sq_nonneg t)]
  have j : t^2 ≤ 6*q/5 := by
    linarith [mul_le_mul_of_nonneg_right (show t^2 ≤ 24/19 by linarith) (sq_nonneg t)]
  rw [le_div_iff₀ (by linarith : 0 < 1-q/10)]
  linarith [mul_le_mul_of_nonneg_right j (sq_nonneg t)]

theorem tune {q r : ℝ} (hq : 0 ≤ q) (hu : q ≤ r) (hr : r ≤ 1) :
    0 < 1-r/(1-r/10)/8 ∧
      1-r/(1-r/10)/8 ≤ 1-q/(1-q/10)/8 ∧
      1-q/(1-q/10)/8 ≤ 1-q/10 := by
  have u : 0 < 1-q/10 := by linarith
  have v : 0 < 1-r/10 := by linarith
  have e : r/(1-r/10) < 8 := (div_lt_iff₀ v).mpr (by linarith)
  have d : q/(1-q/10) ≤ r/(1-r/10) := (div_le_div_iff₀ u v).mpr (by linarith)
  have a : q ≤ q/(1-q/10) := (le_div_iff₀ u).mpr (by nlinarith)
  exact ⟨by linarith,by linarith,by linarith⟩

theorem mix {x v h e : ℝ} (a : x^2+v^2+h^2 ≤ e) (t y : ℝ) :
    |cos y*h*(x*cos t+v*sin t)| ≤ e/2 := by
  have f := PendulumLaw.rotate x v t
  have g : |h*(x*cos t+v*sin t)| ≤ e/2 :=
    abs_le.mpr ⟨by linarith [sq_nonneg (h+(x*cos t+v*sin t))],
                 by linarith [sq_nonneg (h-(x*cos t+v*sin t))]⟩
  rw [mul_assoc,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans g

/-- Bound changes in the projection directly. No bound on the acceleration
    in the second coordinate is needed. -/
theorem project {x y v h f : ℝ → ℝ} {w P e G T : ℝ}
    (dx : ∀ t, HasDerivAt x (v t) t)
    (dy : ∀ t, HasDerivAt y (h t) t)
    (dv : ∀ t, HasDerivAt v (f t - w^2*x t) t)
    (ht : 0 ≤ T) (hw : 0 < w) (hp : 0 < P)
    (energy : ∀ t ∈ Icc 0 T, (w*x t)^2+(v t)^2+(h t)^2 ≤ e)
    (drive : ∀ t ∈ Icc 0 T, |P*f t| ≤ G) :
    |P*x T*sin (y T/P) - P*sin (y 0/P)*(x 0*cos (w*T)+v 0/w*sin (w*T))| ≤
      (e/2+G)*T/w := by
  let d (t : ℝ) := w*(T-t)
  let U (t : ℝ) := w*x t*cos (d t)+v t*sin (d t)
  let A (t : ℝ) := P*sin (y t/P)*U t
  let F (t : ℝ) := cos (y t/P)*h t*U t + P*f t*sin (y t/P)*sin (d t)
  have dd (t : ℝ) : HasDerivAt d (-w) t := by
    unfold d
    simpa using ((hasDerivAt_id' t).const_sub T).const_mul w
  have du (t : ℝ) : HasDerivAt U (f t*sin (d t)) t := by
    unfold U
    convert (((dx t).const_mul w).mul (dd t).cos).add ((dv t).mul (dd t).sin) using 1
    ring
  have da (t : ℝ) : HasDerivAt A (F t) t := by
    unfold A F
    convert ((((dy t).div_const P).sin).const_mul P).mul (du t) using 1
    field_simp
  have est (t : ℝ) (a : t ∈ Icc 0 T) : |F t| ≤ e/2+G := by
    apply (abs_add_le _ _).trans
    refine add_le_add (mix (energy t a) (d t) (y t/P)) ?_
    rw [abs_mul, abs_mul]
    apply (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)).trans
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans (drive t a)
  have u := EvolveLaw.decrease ht
    (fun t => (da t).sub ((hasDerivAt_id' t).const_mul (e/2+G)))
    (fun t a => sub_nonpos.mpr (by simpa using (abs_le.mp (est t a)).2))
  have l := EvolveLaw.decrease ht
    (fun t => (da t).neg.sub ((hasDerivAt_id' t).const_mul (e/2+G)))
    (fun t a => sub_nonpos.mpr (by simpa using neg_le.mp (abs_le.mp (est t a)).1))
  simp [A,U,d] at l u
  rw [mul_comm w T] at l u
  rw [abs_le]
  constructor <;> field_simp <;> (try rw [mul_comm w T]) <;> linarith

theorem readout {x P y A b : ℝ} (hp : 0<P) (hx : |P*x| ≤ A)
    (h : (x/P)^2 ≤ b) :
    |P^2*sin (x/P)*sin y-P*x*sin y| ≤ A*b/6 := by
  have t : P^2*sin (x/P)*sin y-P*x*sin y =
      -(P^2*(x/P-sin (x/P))*sin y) := by field_simp; ring
  rw [t,abs_neg,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg P)]
  apply (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)).trans
  calc
    _ ≤ P^2*(|x/P|^3/6) := mul_le_mul_of_nonneg_left (abs_sub_sin_le _) (sq_nonneg P)
    _ = |P*x| * (x/P)^2/6 := by
      rw [pow_succ |x/P| 2, sq_abs, abs_div, abs_mul,abs_of_pos hp]
      field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul hx h (sq_nonneg _)
      ((abs_nonneg _).trans hx)) (by norm_num)

theorem signs {c f p t a b u v : ℝ} (m : |t-a| ≤ b)
    (g : |f-c| ≤ u) (h : |p| ≤ v) :
    |f*t+p-c*a| ≤ |a| * u+v+|f| * b := by
  rw [show f*t+p-c*a = a*(f-c)+p+f*(t-a) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  apply add_le_add ((abs_add_le _ _).trans (add_le_add ?_ h))
    (mul_le_mul_of_nonneg_left m (abs_nonneg _))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left g (abs_nonneg _)

theorem caps {x a d b L U : ℝ} (pos : d ≤ a+b*x)
    (neg : a ≤ L+U*x) : d-L ≤ (b+U)*x := by linarith

theorem single {d c x B : ℝ} (lo : 0 ≤ x) (hi : x ≤ B)
    (h : max 0 (c*B) < d) : c*x < d := by
  rcases le_total c 0 with e|e
  · exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg e lo) ((le_max_left _ _).trans_lt h)
  · exact ((mul_le_mul_of_nonneg_left hi e).trans (le_max_right _ _)).trans_lt h

theorem conflict {d c y v x : ℝ} (hc : 0<c) (hv : v ≤ 0)
    (h : d*v < y*c) (g : d ≤ c*x) : v*x < y := by
  apply lt_of_mul_lt_mul_right _ hc.le
  linarith [mul_le_mul_of_nonpos_right g hv]

inductive Cut where
  | one (d c : ℤ)
  | two (d c y v : ℤ)

def Cut.ok (B : ℕ) : Cut → Bool
  | .one d c => decide (max 0 (c*B) < d)
  | .two d c y v => decide (0 < c ∧ v ≤ 0 ∧ d*v < y*c)

def Cut.holds (a : ℝ) : Cut → Prop
  | .one d c => (d:ℝ) ≤ (c:ℝ)*a
  | .two d c y v => (d:ℝ) ≤ (c:ℝ)*a ∧ (y:ℝ) ≤ (v:ℝ)*a

theorem Cut.reject {z : Cut} {B : ℕ} {a : ℝ}
    (p : 0 ≤ a) (q : a ≤ B) (h : Cut.ok B z = true) : ¬ Cut.holds a z := by
  cases z with
  | one d c =>
    simp only [Cut.ok,decide_eq_true_eq] at h
    exact not_le.mpr (single (d:=d) (c:=c) p q (by exact_mod_cast h))
  | two d c y v =>
    simp only [Cut.ok,decide_eq_true_eq] at h
    intro w
    exact not_le.mpr (conflict (d:=d) (c:=c) (y:=y) (v:=v)
      (by exact_mod_cast h.1) (by exact_mod_cast h.2.1)
      (by exact_mod_cast h.2.2) w.1) w.2

inductive Tree where
  | done (z : Cut)
  | frequency (l r : Tree)
  | phase (l r : Tree)

def Tree.ok (B : ℕ) : Tree → Bool
  | .done z => Cut.ok B z
  | .frequency l r | .phase l r => Tree.ok B l && Tree.ok B r

/-- A cut is attached to a closed box. On a dividing line either child works. -/
def Tree.fits (a f p : ℝ) : Tree → ℝ → ℝ → ℝ → ℝ → Prop
  | .done z, _, _, _, _ => Cut.holds a z
  | .frequency l r, s, t, u, v =>
    (f ≤ (s+t)/2 ∧ Tree.fits a f p l s ((s+t)/2) u v) ∨
    ((s+t)/2 ≤ f ∧ Tree.fits a f p r ((s+t)/2) t u v)
  | .phase l r, s, t, u, v =>
    (p ≤ (u+v)/2 ∧ Tree.fits a f p l s t u ((u+v)/2)) ∨
    ((u+v)/2 ≤ p ∧ Tree.fits a f p r s t ((u+v)/2) v)

theorem cover {tree : Tree} {B : ℕ} {a : ℝ}
    (p : 0 ≤ a) (q : a ≤ B) (h : Tree.ok B tree = true)
    (f y s t u v : ℝ) : ¬ Tree.fits a f y tree s t u v := by
  induction tree generalizing s t u v with
  | done z =>
    rw [Tree.fits]
    exact Cut.reject p q h
  | frequency l r il ir =>
    simp only [Tree.ok,Bool.and_eq_true] at h
    rw [Tree.fits]
    rintro (⟨_,e⟩|⟨_,e⟩)
    · exact il h.1 _ _ _ _ e
    · exact ir h.2 _ _ _ _ e
  | phase l r il ir =>
    simp only [Tree.ok,Bool.and_eq_true] at h
    rw [Tree.fits]
    rintro (⟨_,e⟩|⟨_,e⟩)
    · exact il h.1 _ _ _ _ e
    · exact ir h.2 _ _ _ _ e

end PhaseLaw
