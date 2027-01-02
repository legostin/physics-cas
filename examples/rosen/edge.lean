-- Exact wave and/or sensor certificate. All noise bands are closed.
import PhysicsCAS.Rosen

noncomputable section
namespace Generated
open Rosen Real
set_option maxHeartbeats 14000000
set_option maxRecDepth 24000
set_option linter.unusedVariables false

def P (x : ℝ) := (1/2 : ℝ) * x^1
def D (x : ℝ) := (1/2 : ℝ) * x^0
def Q (x : ℝ) := (1 : ℝ) * x^0
def W (x : ℝ) := (-1/8 : ℝ) * x^0 + (1/4 : ℝ) * x^1
def DW (x : ℝ) := (1/4 : ℝ) * x^0

private theorem geometry : Envelope P D Q (1/2 : ℝ) (1/4 : ℝ) := by
  refine ⟨by norm_num [P],?_,?_,?_,by constructor <;> norm_num,?_,?_⟩
  · intro x
    convert (((hasDerivAt_id' x).fun_pow 1).const_mul (1/2 : ℝ)) using 1
    · rfl
    unfold D
    ring
  · unfold D
    fun_prop
  · unfold Q
    fun_prop
  · intro x
    unfold strain D Q
    ring
  · intro x hx
    have : 0≤x := hx.1
    unfold Q
    positivity

private theorem integralTest : Average D W DW (1/8 : ℝ) := by
  refine ⟨by norm_num,?_,?_⟩
  · intro x
    convert ((((hasDerivAt_id' x).fun_pow 0).const_mul (-1/8 : ℝ)).add (((hasDerivAt_id' x).fun_pow 1).const_mul (1/4 : ℝ))) using 1
    · rfl
    unfold DW
    ring
  · intro x
    unfold strain D W DW
    ring


theorem frequencies :
    ∀ n : ℕ, 0<n →
    ((∃ e, Solution (profile P n) (Rosen.slope D n) e) ↔ n≤2) ∧
    (n≤2 → Outcome P D (1/8 : ℝ) n) := by
  intro n hn
  have h := cutoff geometry 2 (by norm_num) (by norm_num) (by norm_num) hn
  refine ⟨h,fun u => allCounts geometry integralTest hn ?_⟩
  exact (threshold geometry hn).mp (h.mpr u)

def curve0 (x : ℝ) := (1 : ℝ) * x^0 + (-1 : ℝ) * x^1 + (1 : ℝ) * x^2

def curve1 (x : ℝ) := (1 : ℝ) * x^0 + (-16 : ℝ) * x^1 + (80 : ℝ) * x^2 + (-128 : ℝ) * x^3 + (64 : ℝ) * x^4

theorem reduction0 :
    ∀ x : ℝ, sample D 1 x=curve0 x := by
  intro x
  simp only [sample,harmonic,strain,D,curve0]
  ring

theorem reading0 :
    ∀ z : Launch, z.L≠0 → ∀ s : ℝ, observed (profile P 1) (Rosen.slope D 1) z s=curve0 (sin s^2) := by
  intro z hz s
  rw [prediction ((frequencies 1 (by decide)).2 (by decide)) hz,reduction0]

theorem reduction1 :
    ∀ x : ℝ, sample D 2 x=curve1 x := by
  intro x
  simp only [sample,harmonic,strain,D,curve1]
  ring

theorem reading1 :
    ∀ z : Launch, z.L≠0 → ∀ s : ℝ, observed (profile P 2) (Rosen.slope D 2) z s=curve1 (sin s^2) := by
  intro z hz s
  rw [prediction ((frequencies 2 (by decide)).2 (by decide)) hz,reduction1]

def score (x : ℝ) := |curve0 x - curve1 x|

private theorem partceiling0 (x : ℝ) (hl : (0 : ℝ)≤x) (hr : x≤(69/512 : ℝ)) :
    score x ≤ (17579/20000 : ℝ) := by
  have ha : 0≤x-(0 : ℝ) := sub_nonneg.mpr hl
  have hb : 0≤(69/512 : ℝ)-x := sub_nonneg.mpr hr
  have u0 : 0 ≤ (17579/20000 : ℝ) + (curve0 x - curve1 x) := by
    exact le_trans (by positivity : 0 ≤ (17579/20000 : ℝ) + (671088640/109503 : ℝ) * (x - (0 : ℝ))^1 * ((69/512 : ℝ) - x)^3 + (1536950272/109503 : ℝ) * (x - (0 : ℝ))^2 * ((69/512 : ℝ) - x)^2 + (1164640256/109503 : ℝ) * (x - (0 : ℝ))^3 * ((69/512 : ℝ) - x)^1 + (291770432/109503 : ℝ) * (x - (0 : ℝ))^4) (le_of_eq (by unfold curve0 curve1; ring))
  have u1 : 0 ≤ (17579/20000 : ℝ) - (curve0 x - curve1 x) := by
    exact le_trans (by positivity : 0 ≤ (43990753/671088640000 : ℝ) + (291770432/109503 : ℝ) * ((69/512 : ℝ) - x)^4 + (495993088/109503 : ℝ) * (x - (0 : ℝ))^1 * ((69/512 : ℝ) - x)^3 + (213672320/109503 : ℝ) * (x - (0 : ℝ))^2 * ((69/512 : ℝ) - x)^2 + (813824/36501 : ℝ) * (x - (0 : ℝ))^3 * ((69/512 : ℝ) - x)^1) (le_of_eq (by unfold curve0 curve1; ring))
  have pair : |curve0 x - curve1 x| ≤ (17579/20000 : ℝ) := abs_le.mpr ⟨by linarith,by linarith⟩
  exact pair

private theorem partceiling1 (x : ℝ) (hl : (69/512 : ℝ)≤x) (hr : x≤(35/256 : ℝ)) :
    score x ≤ (17579/20000 : ℝ) := by
  have ha : 0≤x-(69/512 : ℝ) := sub_nonneg.mpr hl
  have hb : 0≤(35/256 : ℝ)-x := sub_nonneg.mpr hr
  have u0 : 0 ≤ (17579/20000 : ℝ) + (curve0 x - curve1 x) := by
    exact le_trans (by positivity : 0 ≤ (73727944383/41943040000 : ℝ) + (1599424 : ℝ) * ((35/256 : ℝ) - x)^4 + (13722112 : ℝ) * (x - (69/512 : ℝ))^1 * ((35/256 : ℝ) - x)^3 + (22598144 : ℝ) * (x - (69/512 : ℝ))^2 * ((35/256 : ℝ) - x)^2 + (10475520 : ℝ) * (x - (69/512 : ℝ))^3 * ((35/256 : ℝ) - x)^1) (le_of_eq (by unfold curve0 curve1; ring))
  have u1 : 0 ≤ (17579/20000 : ℝ) - (curve0 x - curve1 x) := by
    exact le_trans (by positivity : 0 ≤ (17121971/503316480000 : ℝ) + (6500800/3 : ℝ) * ((35/256 : ℝ) - x)^4 + (4029952/3 : ℝ) * (x - (69/512 : ℝ))^1 * ((35/256 : ℝ) - x)^3 + (13769728/3 : ℝ) * (x - (69/512 : ℝ))^3 * ((35/256 : ℝ) - x)^1 + (11299072/3 : ℝ) * (x - (69/512 : ℝ))^4) (le_of_eq (by unfold curve0 curve1; ring))
  have pair : |curve0 x - curve1 x| ≤ (17579/20000 : ℝ) := abs_le.mpr ⟨by linarith,by linarith⟩
  exact pair

private theorem partceiling2 (x : ℝ) (hl : (35/256 : ℝ)≤x) (hr : x≤(1/2 : ℝ)) :
    score x ≤ (17579/20000 : ℝ) := by
  have ha : 0≤x-(35/256 : ℝ) := sub_nonneg.mpr hl
  have hb : 0≤(1/2 : ℝ)-x := sub_nonneg.mpr hr
  have u0 : 0 ≤ (17579/20000 : ℝ) + (curve0 x - curve1 x) := by
    exact le_trans (by positivity : 0 ≤ (12579/20000 : ℝ) + (560576/8649 : ℝ) * ((1/2 : ℝ) - x)^4 + (2228224/8649 : ℝ) * (x - (35/256 : ℝ))^1 * ((1/2 : ℝ) - x)^3 + (1114112/8649 : ℝ) * (x - (35/256 : ℝ))^2 * ((1/2 : ℝ) - x)^2) (le_of_eq (by unfold curve0 curve1; ring))
  have u1 : 0 ≤ (17579/20000 : ℝ) - (curve0 x - curve1 x) := by
    exact le_trans (by positivity : 0 ≤ (3725633/41943040000 : ℝ) + (14080/8649 : ℝ) * (x - (35/256 : ℝ))^1 * ((1/2 : ℝ) - x)^3 + (2249344/8649 : ℝ) * (x - (35/256 : ℝ))^2 * ((1/2 : ℝ) - x)^2 + (2242304/8649 : ℝ) * (x - (35/256 : ℝ))^3 * ((1/2 : ℝ) - x)^1 + (560576/8649 : ℝ) * (x - (35/256 : ℝ))^4) (le_of_eq (by unfold curve0 curve1; ring))
  have pair : |curve0 x - curve1 x| ≤ (17579/20000 : ℝ) := abs_le.mpr ⟨by linarith,by linarith⟩
  exact pair

private theorem partceiling3 (x : ℝ) (hl : (1/2 : ℝ)≤x) (hr : x≤(221/256 : ℝ)) :
    score x ≤ (17579/20000 : ℝ) := by
  have ha : 0≤x-(1/2 : ℝ) := sub_nonneg.mpr hl
  have hb : 0≤(221/256 : ℝ)-x := sub_nonneg.mpr hr
  have u0 : 0 ≤ (17579/20000 : ℝ) + (curve0 x - curve1 x) := by
    exact le_trans (by positivity : 0 ≤ (12579/20000 : ℝ) + (1114112/8649 : ℝ) * (x - (1/2 : ℝ))^2 * ((221/256 : ℝ) - x)^2 + (2228224/8649 : ℝ) * (x - (1/2 : ℝ))^3 * ((221/256 : ℝ) - x)^1 + (560576/8649 : ℝ) * (x - (1/2 : ℝ))^4) (le_of_eq (by unfold curve0 curve1; ring))
  have u1 : 0 ≤ (17579/20000 : ℝ) - (curve0 x - curve1 x) := by
    exact le_trans (by positivity : 0 ≤ (3725633/41943040000 : ℝ) + (560576/8649 : ℝ) * ((221/256 : ℝ) - x)^4 + (2242304/8649 : ℝ) * (x - (1/2 : ℝ))^1 * ((221/256 : ℝ) - x)^3 + (2249344/8649 : ℝ) * (x - (1/2 : ℝ))^2 * ((221/256 : ℝ) - x)^2 + (14080/8649 : ℝ) * (x - (1/2 : ℝ))^3 * ((221/256 : ℝ) - x)^1) (le_of_eq (by unfold curve0 curve1; ring))
  have pair : |curve0 x - curve1 x| ≤ (17579/20000 : ℝ) := abs_le.mpr ⟨by linarith,by linarith⟩
  exact pair

private theorem partceiling4 (x : ℝ) (hl : (221/256 : ℝ)≤x) (hr : x≤(111/128 : ℝ)) :
    score x ≤ (17579/20000 : ℝ) := by
  have ha : 0≤x-(221/256 : ℝ) := sub_nonneg.mpr hl
  have hb : 0≤(111/128 : ℝ)-x := sub_nonneg.mpr hr
  have u0 : 0 ≤ (17579/20000 : ℝ) + (curve0 x - curve1 x) := by
    exact le_trans (by positivity : 0 ≤ (4607434063/2621440000 : ℝ) + (921536 : ℝ) * ((111/128 : ℝ) - x)^4 + (4995584 : ℝ) * (x - (221/256 : ℝ))^1 * ((111/128 : ℝ) - x)^3 + (7250432 : ℝ) * (x - (221/256 : ℝ))^2 * ((111/128 : ℝ) - x)^2 + (3176448 : ℝ) * (x - (221/256 : ℝ))^3 * ((111/128 : ℝ) - x)^1) (le_of_eq (by unfold curve0 curve1; ring))
  have u1 : 0 ≤ (17579/20000 : ℝ) - (curve0 x - curve1 x) := by
    exact le_trans (by positivity : 0 ≤ (264379/20971520000 : ℝ) + (327360 : ℝ) * ((111/128 : ℝ) - x)^4 + (242944 : ℝ) * (x - (221/256 : ℝ))^2 * ((111/128 : ℝ) - x)^2 + (1819136 : ℝ) * (x - (221/256 : ℝ))^3 * ((111/128 : ℝ) - x)^1 + (1248896 : ℝ) * (x - (221/256 : ℝ))^4) (le_of_eq (by unfold curve0 curve1; ring))
  have pair : |curve0 x - curve1 x| ≤ (17579/20000 : ℝ) := abs_le.mpr ⟨by linarith,by linarith⟩
  exact pair

private theorem partceiling5 (x : ℝ) (hl : (111/128 : ℝ)≤x) (hr : x≤(1 : ℝ)) :
    score x ≤ (17579/20000 : ℝ) := by
  have ha : 0≤x-(111/128 : ℝ) := sub_nonneg.mpr hl
  have hb : 0≤(1 : ℝ)-x := sub_nonneg.mpr hr
  have u0 : 0 ≤ (17579/20000 : ℝ) + (curve0 x - curve1 x) := by
    exact le_trans (by positivity : 0 ≤ (17579/20000 : ℝ) + (13874112/4913 : ℝ) * ((1 : ℝ) - x)^4 + (55099392/4913 : ℝ) * (x - (111/128 : ℝ))^1 * ((1 : ℝ) - x)^3 + (72368128/4913 : ℝ) * (x - (111/128 : ℝ))^2 * ((1 : ℝ) - x)^2 + (31457280/4913 : ℝ) * (x - (111/128 : ℝ))^3 * ((1 : ℝ) - x)^1) (le_of_eq (by unfold curve0 curve1; ring))
  have u1 : 0 ≤ (17579/20000 : ℝ) - (curve0 x - curve1 x) := by
    exact le_trans (by positivity : 0 ≤ (795313/2621440000 : ℝ) + (397056/4913 : ℝ) * (x - (111/128 : ℝ))^1 * ((1 : ℝ) - x)^3 + (10876544/4913 : ℝ) * (x - (111/128 : ℝ))^2 * ((1 : ℝ) - x)^2 + (24039168/4913 : ℝ) * (x - (111/128 : ℝ))^3 * ((1 : ℝ) - x)^1 + (13874112/4913 : ℝ) * (x - (111/128 : ℝ))^4) (le_of_eq (by unfold curve0 curve1; ring))
  have pair : |curve0 x - curve1 x| ≤ (17579/20000 : ℝ) := abs_le.mpr ⟨by linarith,by linarith⟩
  exact pair

theorem ceiling :
    ∀ x : ℝ, (0 : ℝ)≤x → x≤(1 : ℝ) → score x≤(17579/20000 : ℝ) := by
  intro x hl hr
  rcases le_total x (69/512 : ℝ) with t|t
  · exact partceiling0 x hl t
  have h1 := t
  rcases le_total x (35/256 : ℝ) with t|t
  · exact partceiling1 x h1 t
  have h2 := t
  rcases le_total x (1/2 : ℝ) with t|t
  · exact partceiling2 x h2 t
  have h3 := t
  rcases le_total x (221/256 : ℝ) with t|t
  · exact partceiling3 x h3 t
  have h4 := t
  rcases le_total x (111/128 : ℝ) with t|t
  · exact partceiling4 x h4 t
  have h5 := t
  exact partceiling5 x h5 hr

theorem point :
    (0 : ℝ)≤(139/1024 : ℝ) ∧ (139/1024 : ℝ)≤(1 : ℝ) ∧ (15099476175/17179869184 : ℝ)≤score (139/1024 : ℝ) := by
  refine ⟨by norm_num,by norm_num,?_⟩
  unfold score
  exact (by norm_num [curve0,curve1,abs_of_nonneg,abs_of_nonpos])

theorem noise :
    2*(0 : ℝ)<(15099476175/17179869184 : ℝ) := by
  norm_num

def ambiguous (x : ℝ) : Prop :=
    (∃ y : ℝ, |y-curve0 x|≤(0 : ℝ) ∧ |y-curve1 x|≤(0 : ℝ))

theorem bands :
    ∀ x, ambiguous x ↔ score x ≤ 2*(0 : ℝ) := by
  intro x
  simp only [ambiguous,separation,score]

theorem distinguishes :
    ¬ ambiguous (139/1024 : ℝ) := by
  exact mt (bands (139/1024 : ℝ)).mp (lt_of_lt_of_le noise point.2.2).not_ge

theorem placement :
    ∀ x, (0 : ℝ)≤x → x≤(1 : ℝ) → ∃ s ∈ Set.Icc (0:ℝ) π, sin s^2=x ∧ sin (π-s)^2=x := by
  exact fun x hl hr => stage ⟨le_trans (by norm_num) hl,le_trans hr (by norm_num)⟩

theorem constraints :
    (∀ n : ℕ, 0<n →
    ((∃ e, Solution (profile P n) (Rosen.slope D n) e) ↔ n≤2) ∧
    (n≤2 → Outcome P D (1/8 : ℝ) n)) ∧
    (∀ x : ℝ, sample D 1 x=curve0 x) ∧
    (∀ z : Launch, z.L≠0 → ∀ s : ℝ, observed (profile P 1) (Rosen.slope D 1) z s=curve0 (sin s^2)) ∧
    (∀ x : ℝ, sample D 2 x=curve1 x) ∧
    (∀ z : Launch, z.L≠0 → ∀ s : ℝ, observed (profile P 2) (Rosen.slope D 2) z s=curve1 (sin s^2)) ∧
    (∀ x : ℝ, (0 : ℝ)≤x → x≤(1 : ℝ) → score x≤(17579/20000 : ℝ)) ∧
    ((0 : ℝ)≤(139/1024 : ℝ) ∧ (139/1024 : ℝ)≤(1 : ℝ) ∧ (15099476175/17179869184 : ℝ)≤score (139/1024 : ℝ)) ∧
    (2*(0 : ℝ)<(15099476175/17179869184 : ℝ)) ∧
    (∀ x, ambiguous x ↔ score x ≤ 2*(0 : ℝ)) ∧
    (¬ ambiguous (139/1024 : ℝ)) ∧
    (∀ x, (0 : ℝ)≤x → x≤(1 : ℝ) → ∃ s ∈ Set.Icc (0:ℝ) π, sin s^2=x ∧ sin (π-s)^2=x) :=
  ⟨frequencies, reduction0, reading0, reduction1, reading1, ceiling, point, noise, bands, distinguishes, placement⟩

end Generated

#print axioms Generated.constraints
#print axioms Rosen.inverse
#print axioms Rosen.torsion
#print axioms Rosen.compatible
#print axioms Rosen.curvature
#print axioms Rosen.solve
#print axioms Rosen.necessary
#print axioms Rosen.firstIntegrals
#print axioms Rosen.velocity
#print axioms Rosen.tracks
#print axioms Rosen.initial
#print axioms Rosen.readout
#print axioms Rosen.transfer
#print axioms Rosen.threshold
#print axioms Rosen.meanValue
#print axioms Rosen.allCounts
#print axioms Rosen.distinct
#print axioms Rosen.unfoldClock
#print axioms Rosen.convertStep
#print axioms Rosen.geodesic
#print axioms Rosen.trajectory
#print axioms Rosen.crossing
#print axioms Rosen.stage
#print axioms Rosen.focusing
#print axioms Rosen.prediction
#print axioms Rosen.separation
#print axioms Rosen.adjacent
#print axioms Rosen.isolatedPeak
