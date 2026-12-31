module

public import PhysicsCAS.CeilingCone
public import PhysicsCAS.LeadingTests
public import PhysicsCAS.LatticeSum

/-! A flux-independent bound for the positive local minima of the
eleven-field leading potential. Both energies omit the same positive
constant. The redundant D slot of a Point is ignored and recomputed. -/
@[expose] public section
noncomputable section
namespace Ceiling
open ScaleOrbit WindingTrial LeadingFields OddLattice

def energy (v : Point) (a c : ℝ) :=
  potential (grid a) c v.n v.m v.G (coords v)

def casimir (v : Point) (a c : ℝ) :=
  c*sumAt (grid a) v/v.volume

theorem fromSign {n : ℝ} (hn : 48<n) (cert : EnergyLimit.Positive n)
    {v : Point} {a c : ℝ} (h : Periods v) (hc : 0 ≤ c)
    (hm : Minimum (grid a) c v) (he : 0 < energy v a c) :
    n*energy v a c < casimir v a c := by
  let w : Point := {v with D:=c*sumAt (grid a) v}
  have hv : 0<w.volume := vol h
  have hd : w.D=c*sumAt (grid a) w := rfl
  have eq : energy v a c=w.inner/w.volume := value hd
  rw [eq] at he ⊢
  have hw : 0<w.inner := (div_pos_iff_of_pos_right hv).mp he
  have e : n*w.inner < w.D :=
    LeadingFields.limit hn cert h hc hd (fun i => nz i.2.2.2.2)
      (converges (v:=w) h a) hm hw
  rw [←mul_div_assoc]
  exact (div_lt_div_iff_of_pos_right hv).mpr e

theorem frontier {v : Point} {a c : ℝ} (h : Periods v) (hc : 0 ≤ c)
    (hm : Minimum (grid a) c v) (he : 0 < energy v a c) :
    96*energy v a c < casimir v a c :=
  fromSign (by norm_num) CeilingCone.constraints h hc hm he

theorem fromSlice {n : ℝ} (hn : 48<n) (cert : EnergyLimit.Positive n)
    {v : Point} {a c : ℝ} (h : Periods v) (hc : 0 ≤ c)
    (hb : v.b=0) (hm : Slice (grid a) c v) (he : 0 < energy v a c) :
    n*energy v a c < casimir v a c := by
  let w : Point := {v with D:=c*sumAt (grid a) v}
  have hv : 0<w.volume := vol h
  have hd : w.D=c*sumAt (grid a) w := rfl
  have eq : energy v a c=w.inner/w.volume := value hd
  rw [eq] at he ⊢
  have hw : 0<w.inner := (div_pos_iff_of_pos_right hv).mp he
  have e : n*w.inner < w.D :=
    LeadingFields.sliceLimit hn cert h hc hd (fun i => nz i.2.2.2.2)
      (converges (v:=w) h a) hb hm hw
  rw [←mul_div_assoc]
  exact (div_lt_div_iff_of_pos_right hv).mpr e

theorem ten {v : Point} {a c : ℝ} (h : Periods v) (hc : 0 ≤ c)
    (hb : v.b=0) (hm : Slice (grid a) c v) (he : 0 < energy v a c) :
    96*energy v a c < casimir v a c :=
  fromSlice (by norm_num) CeilingCone.constraints h hc hb hm he

/-- A sign certificate at n also covers smaller factors above 48.
Change the slack so that the reconstructed energy is unchanged. -/
theorem descend {m n : ℝ} (hm : 48 < m) (hn : m ≤ n)
    (p : EnergyLimit.Positive n) : EnergyLimit.Positive m := by
  intro h t z r hp ht hz hr hnz
  let e := (h+2*t+2*z+r)/(m-48)
  have a : 0 < m-48 := sub_pos.mpr hm
  have b : 0 < n-48 := by linarith
  have he : 0 ≤ e := by unfold e; positivity
  have hh := mul_nonneg (sub_nonneg.mpr hn) he
  have val : (h+2*t+2*z+(r+(n-m)*e))/(n-48) = e := by
    unfold e
    field_simp
    ring
  have eq : EnergyLimit.form n h t z (r+(n-m)*e) = EnergyLimit.form m h t z r := by
    unfold EnergyLimit.form
    rw [val]
  rw [←eq]
  exact p _ _ _ _ hp ht hz (add_nonneg hr hh) (by linarith)

theorem obstruction {n : ℝ} (hn : 4827/50 ≤ n) : ¬ EnergyLimit.Positive n := by
  intro p
  have h := descend (by norm_num : (48:ℝ)<4827/50) hn p 13 0 7 0
    (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num)
  norm_num [EnergyLimit.form] at h

end Ceiling
