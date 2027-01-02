module

public import PhysicsCAS.ProbeLines
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! Euclidean error disks give sharp angular intervals on the sky of
a pair of real channels. The angle is a coordinate on data space. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace PolynomialProbe.Robust
open Real Set
variable {x y r s θ : ℝ} {z : ℂ}

def ray (x : ℝ) : ℂ := ⟨cos x, sin x⟩

theorem unit (a : ℝ) : ‖ray a‖=1 := by
  have v := Complex.sq_norm_sub_sq_re (ray a)
  have h : ‖ray a‖^2=1 := by
    change ‖ray a‖^2 - cos a^2 = sin a^2 at v
    linarith only [v,cos_sq_add_sin_sq a]
  nlinarith only [h,norm_nonneg (ray a)]

theorem ray_mul (a b : ℝ) : ray a * ray b = ray (a+b) := by
  apply Complex.ext <;> simp [ray,cos_add,sin_add,add_comm]

theorem ray_inv (a : ℝ) : ray a * ray (-a) = 1 := by
  rw [ray_mul,add_neg_cancel]
  exact Complex.ext (by simp [ray]) (by simp [ray])

theorem polar (z : ℂ) : ‖z‖ • ray z.arg = z := by
  apply Complex.ext <;> simp [ray,Complex.norm_mul_cos_arg,Complex.norm_mul_sin_arg]

theorem transverse_angles (hr : 0<r) (hs : 0<s) (ne : x≠y) (h : |x-y|<π) :
    transverse (r • ray x) (s • ray y) := by
  have u : sin (x-y) ≠ 0 := by
    rcases lt_or_gt_of_ne ne with a|a
    · rw [←neg_sub, sin_neg]
      exact neg_ne_zero.mpr (sin_pos_of_pos_of_lt_pi (sub_pos.mpr a)
        (by linarith [(abs_lt.mp h).1])).ne'
    exact (sin_pos_of_pos_of_lt_pi (sub_pos.mpr a) (lt_of_le_of_lt (le_abs_self _) h)).ne'
  rw [sin_sub] at u
  intro eq
  simp only [ray,Complex.smul_re,Complex.smul_im,smul_eq_mul] at eq
  apply mul_ne_zero (mul_ne_zero hr.ne' hs.ne') u
  linarith only [eq]

theorem metric (a b r s : ℝ) :
    ‖r • ray a - s • ray b‖^2 =
      (r*cos (a-b)-s)^2+(r*sin (a-b))^2 := by
  have e : (r • ray a - s • ray b)*ray (-b) = r • ray (a-b) - s • (1:ℂ) := by
    rw [sub_mul,smul_mul_assoc,smul_mul_assoc,ray_inv,ray_mul,sub_eq_add_neg a b]
  rw [←mul_one ‖_ - _‖,←unit (-b),←norm_mul,e]
  have k := Complex.sq_norm_sub_sq_re (r • ray (a-b)-s • (1:ℂ))
  simp only [ray,Complex.sub_re,Complex.sub_im,Complex.smul_re,Complex.smul_im,
    smul_eq_mul,Complex.one_re,Complex.one_im,mul_one,mul_zero,sub_zero] at k
  exact sub_eq_iff_eq_add'.mp k

theorem angular (pos : 0≤θ) (short : θ<π/2) (dist : ‖z-1‖ ≤ sin θ) :
    z≠0 ∧ |z.arg|≤θ := by
  have a := (neg_nonpos.mpr pi_div_two_pos.le).trans pi_div_two_pos.le
  have h : sin θ<1 := by
    rw [←sin_pi_div_two]
    exact strictMonoOn_sin ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans pos,short.le⟩
      ⟨a,le_rfl⟩ short
  have re : 0<z.re := by
    have t := (Complex.abs_re_le_norm (z-1)).trans_lt (dist.trans_lt h)
    rw [Complex.sub_re,Complex.one_re] at t
    linarith only [(abs_lt.mp t).1]
  have small := abs_le.mp (Complex.abs_arg_le_pi_div_two_iff.mpr re.le)
  have v := metric z.arg 0 ‖z‖ 1
  have r0 : ray 0=1 := Complex.ext (by simp [ray]) (by simp [ray])
  rw [polar,r0,one_smul,sub_zero] at v
  have e : sin z.arg ^ 2 ≤ sin θ ^ 2 := by
    have mono := pow_le_pow_left₀ (norm_nonneg _) dist 2
    rw [v] at mono
    linarith only [sq_nonneg (‖z‖ - cos z.arg),mono,
      congrArg (fun u : ℝ => ‖z‖^2*u) (sin_sq_add_cos_sq z.arg),sin_sq_add_cos_sq z.arg]
  have le := abs_le.mp ((sq_le_sq.mp e).trans_eq (abs_of_nonneg
    (sin_nonneg_of_nonneg_of_le_pi pos (by linarith [pi_pos]))))
  have mid : θ∈Icc (-(π/2)) (π/2) := ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans pos,short.le⟩
  refine ⟨fun n => by rw [n,Complex.zero_re] at re; exact re.false,abs_le.mpr ⟨?_,?_⟩⟩
  · exact (strictMonoOn_sin.le_iff_le (show -θ∈Icc (-(π/2)) (π/2) from
      ⟨by linarith [mid.2],by linarith [mid.1]⟩) small).mp (by rw [sin_neg];exact le.1)
  exact (strictMonoOn_sin.le_iff_le small mid).mp le.2

theorem uncertainty (pos : 0≤θ) (short : θ<π/2) (x : ℝ) (noise : ‖z‖≤sin θ) :
    ∃ r α : ℝ, 0<r ∧ |α-x|≤θ ∧ ray x + z = r • ray α := by
  let v := (ray x+z)*ray (-x)
  have u : ‖v-1‖≤sin θ := by
    rw [show v=1+z*ray (-x) by unfold v; rw [add_mul,ray_inv],add_sub_cancel_left,
      norm_mul,unit,mul_one]
    exact noise
  obtain ⟨nz,w⟩ := angular pos short u
  refine ⟨‖v‖,v.arg+x,norm_pos_iff.mpr nz,by rwa [add_sub_cancel_right],?_⟩
  rw [←ray_mul,←smul_mul_assoc,polar]
  unfold v
  rw [mul_assoc,ray_mul,neg_add_cancel,show ray 0=1 from by
    exact Complex.ext (by simp [ray]) (by simp [ray]),mul_one]

end PolynomialProbe.Robust
