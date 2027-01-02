module

public import PhysicsCAS.CopySwitch
public import PhysicsCAS.CopyBoost

/-! The largest relative discrepancy over the whole axial and null family.
It is attained exactly at the transition, and a change of frame can tune it. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
@[expose] public section
noncomputable section
namespace CopyBound.Nearest
open Set Wave

def peak (t : ℝ) := 4*(critical t)^2/(6+4*(critical t)^2)

variable {D N r t : ℝ}

theorem equal_scores (ht : 0<t) (e : crossing t=0) :
    score D (critical t*D) t = 6*D^2 := by
  have line : tilt D (critical t*D) t=0 := by rw [threshold e]; ring
  have m := identity line
  rw [e,mul_zero,mul_eq_zero_iff_right (by positivity),mul_eq_zero_iff_right (by positivity)] at m
  exact sub_eq_zero.mp m

theorem common (ht : 0<t) (e : crossing t=0) : shape (t^2)=4*critical t^2 := by
  have line : tilt 1 (critical t*1) t=0 := by rw [threshold e]; ring
  have k := transverse_error ht line
  rw [equal_scores ht e] at k
  linarith only [k]

theorem costs (d : 0<D) (n : 0<N) (ht : 0<t) (e : crossing t=0)
    (pos : 0<r) (h : tilt D N r=0) :
    (N ≤ critical t*D → errorSq D N r=4*N^2) ∧
    (critical t*D < N → errorSq D N r=D^2*shape (r^2)) := by
  constructor
  · intro a
    rw [errorSq,best,max_eq_left ((axial d n ht e pos h).mpr a)]
    ring
  intro a
  rw [errorSq,best,max_eq_right (lt_of_not_ge
    (mt (axial d n ht e pos h).mp a.not_ge)).le,transverse_error pos h]

theorem max_error (d : 0<D) (n : 0<N) (ht : 0<t) (e : crossing t=0)
    (pos : 0<r) (h : tilt D N r=0) :
    errorSq D N r ≤ 4*(critical t*D)^2 := by
  rcases le_or_gt N (critical t*D) with k|k
  · rw [(costs d n ht e pos h).1 k]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ n.le k _) (by norm_num)
  have v : r<t := lt_of_not_ge (mt (ratio d n ht e pos h).mp k.not_ge)
  have l := shape_strict (sq_nonneg r) (sq_nonneg t) (sq_lt_sq' (by linarith) v)
  rw [common ht e] at l
  rw [(costs d n ht e pos h).2 k]
  nlinarith only [mul_le_mul_of_nonneg_left l.le (sq_nonneg D)]

theorem relative (d : 0<D) (n : 0<N) (ht : 0<t) (e : crossing t=0)
    (pos : 0<r) (h : tilt D N r=0) :
    errorSq D N r / (6*D^2+4*N^2) ≤ peak t := by
  have b := max_error d n ht e pos h
  have a : errorSq D N r ≤ 4*N^2 := by rw [minimum pos h]; exact min_le_left _ _
  rw [peak,div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [b,mul_le_mul_of_nonneg_left a (sq_nonneg (critical t))]

theorem equality (d : 0<D) (n : 0<N) (ht : 0<t) (e : crossing t=0)
    (pos : 0<r) (h : tilt D N r=0) :
    errorSq D N r / (6*D^2+4*N^2) = peak t ↔ N=critical t*D := by
  rw [peak,div_eq_div_iff (by positivity) (by positivity)]
  have c : 0<critical t := by unfold critical; positivity
  have a : errorSq D N r ≤ 4*N^2 := by rw [minimum pos h]; exact min_le_left _ _
  have b := max_error d n ht e pos h
  constructor
  · intro eq
    have sq : N^2=(critical t*D)^2 := by
      apply le_antisymm
      · apply le_of_mul_le_mul_left _ (sq_pos_of_pos c)
        nlinarith only [eq,b,mul_le_mul_of_nonneg_left b (sq_nonneg (critical t))]
      nlinarith only [eq,a,mul_le_mul_of_nonneg_left a (sq_nonneg (critical t))]
    exact (sq_eq_sq₀ n.le (mul_pos c d).le).mp sq
  intro eq
  rw [(costs d n ht e pos h).1 eq.le,eq]
  ring

/-- The family is normalized by two positive amplitudes. Each one can be
brought to the switch by an explicit complex orthogonal congruence. -/
theorem peak_frame {d n : ℂ} (hd : d≠0) (hn : n≠0) (ht : 0<t) (e : crossing t=0) :
    ∃ (M : Tensor) (m : ℂ), M.transpose * M=1 ∧ M.det=1 ∧
      M * family d n * M.transpose = family d m ∧
      ‖m‖=critical t*‖d‖ ∧
      IsLeast {x : ℝ | ∃ Q : Tensor, Fits Q ∧ power (family d m-Q)=x}
        (peak t * power (family d m)) := by
  have dd := norm_pos_iff.mpr hd
  have nn := norm_pos_iff.mpr hn
  have c : 0<critical t := by unfold critical; positivity
  let b := Real.sqrt (critical t*‖d‖/‖n‖)
  have pos : 0<b := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨M,o,p,q⟩ := boost b pos d n
  let m := (b:ℂ)^2*n
  have eq : ‖m‖=critical t*‖d‖ := by
    rw [show m=(b:ℂ)^2*n from rfl,norm_mul,norm_pow,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos pos]
    exact (congrArg (· * ‖n‖) (Real.sq_sqrt (by positivity : 0≤critical t*‖d‖/‖n‖))).trans
      (div_mul_cancel₀ _ nn.ne')
  have mm : 0<‖m‖ := eq.symm ▸ (mul_pos c dd)
  have k : tilt ‖d‖ ‖m‖ t=0 := by rw [threshold e,eq]; ring
  refine ⟨M,m,o,p,q,eq,?_⟩
  have l := (div_eq_iff (by positivity)).mp ((equality dd mm ht e ht k).mpr eq)
  rw [power_family,←l]
  exact exact_distance hd (norm_pos_iff.mp mm) ht k

/-- Certified numerical brackets for the amplitude ratio and for the relative
Frobenius distance itself. The latter is the square root of peak. -/
theorem peak_bounds (ht : 0<t) (e : crossing t=0) :
    (0.82994921:ℝ) < critical t ∧ critical t < 0.82994922 ∧
    (0.56097941:ℝ)^2 < peak t ∧ peak t < 0.56097942^2 := by
  have lo : (0.6515935176:ℝ) < t :=
    (crossing_strict.lt_iff_lt (by norm_num) ht.le).mp (by rw [e]; norm_num [crossing])
  have hi : t < (0.6515935177:ℝ) :=
    (crossing_strict.lt_iff_lt ht.le (by norm_num)).mp (by rw [e]; norm_num [crossing])
  have lower : (0.829949217:ℝ) < critical t := by
    unfold critical
    have := pow_lt_pow_left₀ lo (by norm_num) (by decide : 3≠0)
    linarith
  have upper : critical t < (0.829949219:ℝ) := by
    unfold critical
    have := pow_lt_pow_left₀ hi ht.le (by decide : 3≠0)
    linarith
  refine ⟨by linarith,by linarith,?_⟩
  have a : 0<(6:ℝ)+4*critical t^2 := by positivity
  rw [peak,lt_div_iff₀ a,div_lt_iff₀ a]
  constructor
  · nlinarith only [pow_lt_pow_left₀ lower (by norm_num) (by decide : 2≠0)]
  · nlinarith only [pow_lt_pow_left₀ upper (by linarith) (by decide : 2≠0)]


end CopyBound.Nearest
