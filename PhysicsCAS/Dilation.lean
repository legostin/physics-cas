module

public import PhysicsCAS.ScaleOrbit
public import PhysicsCAS.PowerTest
public import PhysicsCAS.Flux
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Three scale variations give necessary conditions on the leading
potential, independently of the values of the quantized fluxes. -/
@[expose] public section
noncomputable section
namespace Dilation
open GaugeCeiling ScaleOrbit Real Filter Set Topology
set_option maxHeartbeats 1800000

def Stationary (z : Terms) : Prop :=
  deriv (fun i => z.orbit i 1 1) 1 = 0 ∧
  deriv (fun j => z.orbit 1 j 1) 1 = 0 ∧ deriv (z.orbit 1 1) 1 = 0

def Domain (z : Terms) : Prop :=
  0 < z.a ∧ 0 < z.l ∧ 0 < z.H ∧ 0 ≤ z.P ∧ 0 ≤ z.B ∧ 0 ≤ z.C

theorem domain {v : Point} (hx : 0<v.X) (hy : 0<v.Y) (hu : 0<v.U) (hv : 0<v.V)
    (hf : 0<v.F) (hz : 0<v.Z) : Domain v.data := by
  have := charge_pos
  simp only [Domain,Point.data,bend,magnetic]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> positivity

theorem base (z : Terms) (h : deriv (fun i => z.orbit i 1 1) 1 = 0) :
    z.a*(z.l-z.a)/2 = z.energy+2*(z.H+z.P+z.B+z.C) := by
  have p : (fun i => z.orbit i 1 1) =
      cubic z.a z.l (z.H+z.P+z.B+z.C) (z.l^2*z.w^2/4+z.Q-z.D) := by
    funext i
    unfold Terms.orbit cubic
    ring
  rw [p,(slope _ _ _ _).deriv,← p] at h
  unfold Terms.energy
  linarith

theorem other (z : Terms) (h : deriv (fun j => z.orbit 1 j 1) 1 = 0) :
    z.a*(z.l-z.a)/2 = z.energy+2*(z.Q+z.B+z.C) := by
  have p : (fun j => z.orbit 1 j 1) =
      cubic z.a z.l (z.Q+z.B+z.C) (z.l^2*z.w^2/4+z.H+z.P-z.D) := by
    funext j
    unfold Terms.orbit cubic
    ring
  rw [p,(slope _ _ _ _).deriv,← p] at h
  unfold Terms.energy
  linarith

theorem radialSlope (z : Terms) :
    HasDerivAt (z.orbit 1 1) (7*z.energy - radialA z + z.C) 1 := by
  have d := hasDerivAt_id' (1:ℝ)
  have h := (d.pow 6).mul ((((d.const_mul (radialB z)).const_add
    (radialA z))).add ((d.pow 2).const_mul z.C))
  unfold Terms.energy
  rw [radial]
  convert h using 1
  simp only [Pi.add_apply,Pi.pow_apply]
  ring

theorem balances {z : Terms} (hs : Stationary z) :
    z.Q = z.H+z.P ∧ radialA z = z.C+7*z.energy ∧
    z.a*(z.l-z.a)/2 = z.energy+2*(z.H+z.P+z.B+z.C) := by
  obtain ⟨h₁,h₂,h₃⟩ := hs
  rw [(radialSlope z).deriv] at h₃
  exact ⟨by linarith [base z h₁,other z h₂], by linarith,base z h₁⟩

/-- Strict even for negative energy. -/
theorem critical {z : Terms} (hd : Domain z) (hs : Stationary z) :
    1/15 < z.a/z.l ∧ z.a/z.l < 1 := by
  obtain ⟨ha,hl,hh,hp,hb,hc⟩ := hd
  obtain ⟨_,hr,hi⟩ := balances hs
  have h : (z.a-z.l)^2/4 < 7*z.a*(z.l-z.a)/2 := by
    unfold radialA at hr
    linarith [mul_nonneg (sq_nonneg z.l) (sq_nonneg z.w)]
  have up : z.a < z.l := by
    by_contra! bad
    linarith [sq_nonneg (z.a-z.l),mul_nonneg ha.le (sub_nonneg.mpr bad)]
  refine ⟨(lt_div_iff₀ hl).mpr ?_,(div_lt_one hl).mpr up⟩
  by_contra! bad
  linarith [mul_nonneg (sub_nonneg.mpr bad) (sub_nonneg.mpr up.le)]

def OrbitMin (z : Terms) : Prop :=
  IsLocalMin (fun p : ℝ × ℝ × ℝ => z.orbit p.1 p.2.1 p.2.2) (1,1,1)

def PhysicalMin (v : Point) : Prop :=
  IsLocalMin (fun p : ℝ × ℝ × ℝ =>
    p.1*p.2.1/p.2.2^20*(v.scale p.1 p.2.1 p.2.2).inner) (1,1,1)

theorem pullback {v : Point} (h : PhysicalMin v) : OrbitMin v.data := by
  let f := fun p : ℝ × ℝ × ℝ => (p.1,p.2.1,p.2.2^(-1/6 : ℝ))
  have one : f (1,1,1) = (1,1,1) := by simp [f]
  have hc : ContinuousAt f (1,1,1) := by unfold f; fun_prop (disch := norm_num)
  have ht := hc.tendsto
  rw [one] at ht
  have hp : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (1,1,1), 0 < p.2.2 := by
    exact (continuous_snd.comp continuous_snd).continuousAt.eventually
      (Ioi_mem_nhds (show (0:ℝ) < 1 by norm_num))
  filter_upwards [ht.eventually h,hp] with p hm hu
  have r : 1 / (p.2.2 ^ (-1/6:ℝ))^6 = p.2.2 := by
    rw [← Real.rpow_mul_natCast hu.le]
    norm_num [show (-1/6:ℝ)*6 = -1 by norm_num, Real.rpow_neg_one]
  dsimp only [f] at hm
  rw [restriction _ _ _ (by norm_num : (0:ℝ)<1),
      restriction _ _ _ (Real.rpow_pos_of_pos hu _),r] at hm
  simpa only [one_pow,div_one] using hm

theorem stationary {z : Terms} (h : OrbitMin z) : Stationary z := by
  exact ⟨(IsLocalMin.comp_continuous (g:=fun i : ℝ => (i,1,1)) (b:=1)
    h (by fun_prop)).deriv_eq_zero,
    (IsLocalMin.comp_continuous (g:=fun j : ℝ => (1,j,1)) (b:=1)
    h (by fun_prop)).deriv_eq_zero,
    (IsLocalMin.comp_continuous (g:=fun u : ℝ => (1,1,u)) (b:=1)
    h (by fun_prop)).deriv_eq_zero⟩

theorem test {z : Terms} (h : OrbitMin z) : IsLocalMin (testPath z) 1 := by
  let f := fun t : ℝ => ((1:ℝ),t,1/t^2)
  have one : f 1 = (1,1,1) := by simp [f]
  unfold OrbitMin at h
  rw [← one] at h
  exact h.comp_continuous (by unfold f; fun_prop (disch := norm_num))

theorem stability {z : Terms} (ha : 0 < z.a) (hl : 0 < z.l) (hm : OrbitMin z) :
    143*z.energy < 2*z.a^2-3*z.a*z.l/2 := by
  have h := test hm
  rw [fourPowers] at h
  have e := ScaleStability.sharp (by positivity) h
  rw [←fourPowers] at e
  simp only [testPath,one_pow,div_one] at e
  unfold Terms.energy
  linarith

theorem stable {z : Terms} (hd : Domain z) (hm : OrbitMin z) (he : 0 ≤ z.energy) :
    3/4 < z.a/z.l ∧ z.a/z.l < 1 := by
  have up := (critical hd (stationary hm)).2
  obtain ⟨ha,hl,_⟩ := hd
  refine ⟨(lt_div_iff₀ hl).mpr ?_,up⟩
  by_contra! bad
  linarith [stability ha hl hm,mul_nonneg ha.le (sub_nonneg.mpr bad)]

theorem strip {v : Point} (hx : 0<v.X) (hy : 0<v.Y) (hu : 0<v.U) (hv : 0<v.V)
    (hf : 0<v.F) (hw : 0<v.W) (hz : 0<v.Z) (hm : PhysicalMin v) (he : 0 ≤ v.inner) :
    let R := gaugeSq v.X v.Y v.U v.V v.F v.W * product5 v.U v.V v.F v.W v.Z
    12*(2*π)^10 < R ∧ R < 16*(2*π)^10 := by
  rw [←recover] at he
  obtain ⟨lo,hi⟩ := stable (domain hx hy hu hv hf hz) (pullback hm) he
  dsimp only
  rw [cancellation hx hy hu hv hf hw hz]
  change 12*(2*π)^10 < 16*(2*π)^10*(v.data.a/v.data.l) ∧
    16*(2*π)^10*(v.data.a/v.data.l) < 16*(2*π)^10
  have h : 0 < 16*(2*π)^10 := by positivity
  exact ⟨by linarith [mul_lt_mul_of_pos_left lo h], mul_lt_of_lt_one_right h hi⟩

/-- The bulk a⁸ operator and reflected winding insertion of study 107.
J and T are signed contributions to the potential at the point. -/
def corrected (b c a k J T : ℝ) :=
  PowerTest.profile (-13) (-11) (-10) (-9) b c a k
    (fun x => PowerTest.power (-19) J x + PowerTest.power (-53/3) T x)

theorem sensitivity (b c a k J T : ℝ) (hm : IsLocalMin (corrected b c a k J T) 0) :
    143*(b+c-a+k+J+T) ≤ 8*k - 3*a + 48*J + (280/9)*T := by
  have h := PowerTest.eliminate (-13) (-11) (-10) (-9) b c a k
    (g:=fun t => PowerTest.power (-19) (-19*J) t +
      PowerTest.power (-53/3) ((-53/3)*T) t)
    (fun t => (PowerTest.diff _ _ t).add (PowerTest.diff _ _ t))
    ((PowerTest.diff (-19) (-19*J) 0).add (PowerTest.diff (-53/3) ((-53/3)*T) 0)) hm
  simp only [PowerTest.profile,PowerTest.power,PowerTest.residue,mul_zero,exp_zero,mul_one] at h
  linarith

/-- Homogeneity of the full sum, independent of term count or evaluation.
The length used here is the Euclidean norm of a winding vector. -/
theorem winding {ι : Type*} (r : ι → ℝ) (s : ℝ) :
    (∑' i, 1/(s^2*r i)^11) = (∑' i, 1/(r i)^11)/s^22 := by
  rw [div_eq_mul_inv, ←tsum_mul_right]
  congr 1
  funext i
  rw [mul_pow,←pow_mul]
  simp only [one_div,mul_inv_rev]

theorem floorRatio {b c a k q B C A K : ℝ}
    (hm : IsLocalMin (PowerTest.profile b c a k B C A K (PowerTest.power 0 0)) 0)
    (he : 0 ≤ B+C-A+K) (hp : 0 ≤ b*c) (hk : 0 < PowerTest.residue b c k)
    (hq : q*PowerTest.residue b c k = PowerTest.residue b c a) :
    q*A ≤ K := by
  have h := PowerTest.extra _ _ _ _ _ _ _ _ _ _ hm
  rw [←hq,mul_zero,add_zero,add_zero] at h
  apply (mul_le_mul_iff_right₀ hk).mp
  linarith [mul_nonneg hp he]

end Dilation
