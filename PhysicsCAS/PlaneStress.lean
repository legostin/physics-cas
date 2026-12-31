module

public import PhysicsCAS.PlaneShear

/-! Two independent upper bounds for the admissible shear.
Both give strict cubic inequalities because the gap and C are positive. -/
@[expose] public section
noncomputable section
namespace PlaneContraction
open ScaleOrbit FluxBalance Dilation LeadingFields WindingTrial CeilingBudget
  ScaleCurvature OddLattice
set_option maxHeartbeats 2100000

variable {s : State}

theorem stress (he : 0<s.E) (hm : ∀ k, 0 ≤ response s k) :
    shear s^2 ≤ (I s.terms-Y s)*J s.terms := by
  have h (k : ℝ) : 0 ≤ I s.terms-Y s+2*k*shear s+k^2*(J s.terms-X s) := by
    have e : I s.terms-Y s+2*k*shear s+k^2*(J s.terms-X s)=response s k := by
      simp only [I,J,X,Y,M,response,State.terms,State.E]
      ring
    rw [e]
    exact hm k
  have a : 0 ≤ I s.terms-Y s := by linarith [h 0]
  have b : 0 < J s.terms-X s := by
    have e : J s.terms-X s=M s+s.E/2 := by
      simp only [J,M,X,Y,State.E,State.terms]
      ring
    rw [e]
    unfold M Y
    positivity
  exact (discriminant b h).trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (by unfold X; positivity)) a)

theorem secondBound (hd : Domain s.terms) (hs : Balanced s)
    (hb : s.terms.B=0) (he : 0<s.E) (hm : ∀ k, 0 ≤ response s k) :
    cross s.terms ^ 2 ≤ I s.terms*J s.terms-correction s.terms := by
  obtain ⟨sum,ct⟩ := small hd hs.1 hb he
  have hx := coupled hs.2.1 hs.2.2.1 ct
  have x : 0 ≤ X s := by unfold X; positivity
  have y : 0 ≤ Y s := by unfold Y; positivity
  have yl : Y s ≤ sumPQ s.terms := by rw [sum_eq]; linarith
  have t := y.trans yl
  have e : L s.terms*s.terms.w^2 ≤ Z s.terms := by
    unfold Z L
    linarith [(identities hs.1 hb).2.2.2,sq_nonneg (s.terms.a-s.terms.l)]
  have u : X s ≤ 2*Z s.terms := by
    have q := mul_le_mul_of_nonneg_right (yl.trans sum) (sq_nonneg s.terms.w)
    change X s ≤ 4*s.terms.w^2*Y s at hx
    linarith
  have j : sumPQ s.terms ≤ J s.terms := by
    change 0<s.terms.energy at he
    unfold sumPQ J
    linarith [mul_nonneg (sq_nonneg s.terms.l) (sq_nonneg s.terms.w)]
  have b : sumPQ s.terms-2*Z s.terms ≤ Y s := by rw [sum_eq]; linarith
  have lower := mul_le_mul b j t y
  have upper := mul_le_mul e yl y (le_trans (by unfold L; positivity) e)
  unfold correction
  linarith [stress he hm,compare hx]

variable {z : Terms}

theorem strict (hd : Domain z) (hm : OrbitMin z) (hb : z.B=0) (he : 0<z.energy)
    {f : ℝ} (hp : cross z ^ 2 ≤ I z*J z-f) :
    Z z*K z^2-(available z-f)*ScaleCurvature.cost z < 0 := by
  have ha := (critical hd (stationary hm)).2
  have g : 0 < gap z := by
    have a := (div_lt_one hd.2.1).mp ha
    exact div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr a.ne)) (by norm_num)
  have hc := radialCost hm
  have b := mul_pos g (show 0<z.C by linarith)
  have e : Z z*R z < available z-f := by linarith [identity (stationary hm) hb]
  have hr : 0 < R z := by unfold R; linarith [sq_nonneg z.a]
  have hk := ScaleCurvature.restriction hm hb hr
  have hz : 0 ≤ Z z := by
    unfold Z
    rw [←(identities (stationary hm) hb).2.2.2]
    positivity
  have k : 0 < K z := by
    unfold K
    linarith [(identities (stationary hm) hb).1,hd.2.2.1,hd.2.2.2.1]
  have ht := pos_of_mul_pos_right ((sq_pos_of_pos k).trans_le hk) hr.le
  rw [sub_neg]
  calc
    _ ≤ Z z*(R z*ScaleCurvature.cost z) := mul_le_mul_of_nonneg_left hk hz
    _ = Z z*R z*ScaleCurvature.cost z := (mul_assoc ..).symm
    _ < _ := mul_lt_mul_of_pos_right e ht

end PlaneContraction
