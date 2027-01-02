module

public import PhysicsCAS.ProbeFinite
public import Mathlib.Algebra.Order.Round

/-! Every planar point can be moved onto one of d fixed lines at cost
at most sin(π/(2d)) times the original norm. The line and the displacement
can be chosen separately for each point, including the origin. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace PolynomialProbe.Robust.Relative
open Set Real
variable {d : ℕ}

def line (i : Fin d) := ray (i.val*sector d)

theorem nearest (hd : 0<d) (x : ℝ) :
    ∃ i : Fin d, ∃ m : ℤ, |x-(i.val*sector d+m*π)|≤sector d/2 := by
  obtain ⟨pos,full⟩ := width hd
  let n := round (x/sector d)
  have close : |x-(n:ℝ)*sector d|≤sector d/2 := by
    have le := mul_le_mul_of_nonneg_right (abs_sub_round (x/sector d)) pos.le
    rw [←abs_of_pos pos,←abs_mul] at le
    rw [abs_of_pos pos,sub_mul,div_mul_cancel₀ _ pos.ne'] at le
    exact le.trans_eq (by ring)
  have dp : (0:ℤ)<d := by exact_mod_cast hd
  let i : Fin d := ⟨(n%d).toNat,by
    have lo := Int.emod_nonneg n dp.ne'
    have hi := Int.emod_lt_of_pos n dp
    omega⟩
  have equation : (i.val:ℤ) + (n/d)*(d:ℤ) = n := by
    rw [show (i.val:ℤ)=n%d from Int.toNat_of_nonneg (Int.emod_nonneg n dp.ne'),mul_comm]
    exact Int.emod_add_mul_ediv n _
  have r : (i.val:ℝ)+((n/d:ℤ):ℝ)*d=n := by exact_mod_cast equation
  refine ⟨i,n/d,?_⟩
  rw [show (i.val:ℝ)*sector d+((n/d:ℤ):ℝ)*π=(n:ℝ)*sector d by
    rw [←full,←mul_assoc,←add_mul,r]]
  exact close

theorem project_direction (z : ℂ) (b : ℝ) (m : ℤ) {θ : ℝ}
    (pos : 0≤θ) (bound : θ≤π/2) (loc : |z.arg-(b+m*π)|≤θ) :
    ∃ r : ℝ, ‖r • ray b-z‖≤sin θ*‖z‖ := by
  let a := b+m*π
  have u : z.arg-a ∈ Icc (-(π/2)) (π/2) := by
    obtain ⟨l,r⟩ := abs_le.mp loc
    exact ⟨by unfold a; linarith only [bound,l],r.trans bound⟩
  have v : -θ∈Icc (-(π/2)) (π/2) := by
    constructor <;> linarith only [pos,bound,pi_pos]
  have small : |sin (z.arg-a)|≤sin θ := by
    rw [abs_le,←sin_neg]
    have right : θ∈Icc (-(π/2)) (π/2) := ⟨by linarith only [pi_pos,pos],bound⟩
    exact ⟨strictMonoOn_sin.monotoneOn v u (abs_le.mp loc).1,
      strictMonoOn_sin.monotoneOn u right (abs_le.mp loc).2⟩
  let r := ‖z‖*cos (z.arg-a)
  have v : ray a=((-1:ℝ)^m) • ray b := by
    apply Complex.ext <;> simp only [Complex.smul_re,Complex.smul_im,
      smul_eq_mul,ray,a,cos_add_int_mul_pi,sin_add_int_mul_pi]
  refine ⟨r*(-1)^m,?_⟩
  rw [mul_smul,←v,norm_sub_rev]
  have h := metric z.arg a ‖z‖ r
  rw [polar,show ‖z‖*cos (z.arg-a)=r from rfl,sub_self,zero_pow (by decide : 2≠0),
    zero_add] at h
  have y := sq_le_sq.mp h.le
  rw [abs_of_nonneg (norm_nonneg _),abs_mul,abs_of_nonneg (norm_nonneg _)] at y
  apply y.trans
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right small (norm_nonneg _)

theorem project (hd : 0<d) (z : ℂ) :
    ∃ i : Fin d, ∃ R : ℝ, ‖R • line i-z‖≤threshold d*‖z‖ := by
  obtain ⟨i,m,u⟩ := nearest hd z.arg
  exact ⟨i,project_direction z _ m (half_pos (width hd).1).le (halfSector hd).2 u⟩

end PolynomialProbe.Robust.Relative
