module

public import PhysicsCAS.FluxTrial

/-! A finite decrease certificate between different fluxes. It makes
no assumption on intermediate critical points and warrants no claim
of stability or stationarity at the constructed endpoint. -/
@[expose] public section
noncomputable section
namespace Rescale
open FluxBalance FluxTrial ScaleOrbit Dilation
set_option maxHeartbeats 1900000

variable {s : State}

theorem coefficient (h : Valid s) (hs : Balanced s) :
    (s.a-s.l)^2/4 + 23*s.l^2*s.w^2/120 ≤ A s-J s := by
  have e := budget' h hs
  have x : 4*(A s-J s) = (s.a-s.l)^2 +
      (s.l^2-s.p^2-s.l^2*s.x^2)*s.w^2 + (s.l*s.x-s.p*s.w)^2 := by
    unfold A J State.p
    ring
  linarith [mul_le_mul_of_nonneg_right e (sq_nonneg s.w),sq_nonneg (s.l*s.x-s.p*s.w)]
where
  budget' (hh : Valid s) (bh : Balanced s) : s.p^2+s.l^2*s.x^2 ≤ 7*s.l^2/30 := by
    have b := FluxBalance.budget bh
    have hb := (FluxBalance.domain hh).2.2.2.2.1
    have g := (balances bh.1).1
    simp only [State.terms] at b hb g
    linarith [sq_nonneg (s.a-8*s.l/15),sq_nonneg (s.l*s.w),sq_nonneg s.T,hh.2.2.1]

theorem positive (h : Valid s) (hs : Balanced s) : 0 < A s-J s := by
  have up : s.a/s.l < 1 := (critical (FluxBalance.domain h) hs.1).2
  have a := sq_pos_of_ne_zero (sub_ne_zero.mpr ((div_lt_one h.2.1).mp up).ne)
  linarith [coefficient h hs,sq_nonneg (s.l*s.w)]

theorem finite (h : Valid s) (hs : Balanced s) {z : ℝ} (hz : 0 ≤ z) (hu : z<1) :
    trial s z < s.E := by
  have p : 0 ≤ A s := by unfold A; positivity
  have q : 0 < (1+z)*A s-J s+s.terms.B := by
    linarith [positive h hs,mul_nonneg hz p,(FluxBalance.domain h).2.2.2.2.1]
  exact add_lt_of_neg_right _ (mul_neg_of_neg_of_pos (sub_neg.mpr hu) q)

theorem drop {v : Point} (hf : 0<v.F) (h : Valid (ofPoint v)) (hs : Fixed (ofPoint v))
    {t : ℝ} (ht : 1<t) :
    t^20*(move v t).inner < t^42*v.inner := by
  have hp : 0<t := lt_trans zero_lt_one ht
  rw [factor v hf hp,←FluxBalance.recover v hf]
  apply mul_lt_mul_of_pos_left _ (pow_pos hp 42)
  exact finite h (balanced h hs) (by positivity)
    ((div_lt_one (pow_pos hp 3)).mpr (one_lt_pow₀ ht (by decide)))

theorem negative {v : Point} (hf : 0<v.F) (h : Valid (ofPoint v)) (hs : Fixed (ofPoint v))
    (en : v.inner ≤ 0) {t : ℝ} (ht : 1<t) : (move v t).inner < 0 := by
  have hp : 0<t := lt_trans zero_lt_one ht
  have e := (drop hf h hs ht).trans_le (mul_nonpos_of_nonneg_of_nonpos (by positivity) en)
  exact neg_of_mul_neg_right e (by positivity)

/-- Compare two omission sets after cancelling every shared price.
u, v are sums of nominal prices on the two differences, and a, b
are their perturbed sums. -/
theorem robust {u v a b r z : ℝ} (pos : 0 < u+v) (hr : z<r)
    (limit : (1+r)*u ≤ (1-r)*v)
    (high : a ≤ (1+z)*u) (low : (1-z)*v ≤ b) : a<b := by
  linarith [mul_pos (sub_pos.mpr hr) pos]

theorem boundary {u v : ℝ} (p : 0<u) (q : u<v) :
    let r := (v-u)/(v+u)
    0<r ∧ r<1 ∧ (1+r)*u=(1-r)*v := by
  have h : 0<v+u := by linarith
  dsimp only
  exact ⟨div_pos (sub_pos.mpr q) h,(div_lt_one h).mpr (by linarith),by field_simp; ring⟩

end Rescale
