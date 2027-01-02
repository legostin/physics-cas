module

public import PhysicsCAS.ProbeAngles

/-! If the admissible angle on each side is less than half a sector,
two nearby observations must use the same projective root. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace PolynomialProbe.Robust
open Real Set
variable {d : ℕ} {θ h x : ℝ} {p : Coeff}

def sector (d : ℕ) := π/(d:ℝ)

theorem width (hd : 0<d) : 0<sector d ∧ (d:ℝ)*sector d=π :=
  ⟨div_pos pi_pos (by positivity),mul_div_cancel₀ π (by positivity)⟩

theorem separated {δ : ℝ} (pos : 0<δ) (ht : 0<h) (eq : d*δ+h=π) (gap : 2*θ<δ)
    {i j : Fin d} {a b : ℝ} (le : i≤j)
    (left : a∈Icc (x+i.val*δ-θ) (x+i.val*δ+θ+h))
    (right : b∈Icc (x+h+j.val*δ-θ) (x+j.val*δ+θ+h)) :
    |a-b|<π ∧ (i<j → a<b) := by
  have n : (0:ℝ)≤ i.val*δ := by positivity
  have top : ((j.val:ℝ)+1)*δ+h≤π := by
    rw [←eq,add_le_add_iff_right]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast j.isLt) pos.le
  have m : (i.val:ℝ)*δ≤j.val*δ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show i.val≤j.val from le)) pos.le
  constructor
  · rw [abs_lt]
    constructor <;> linarith only [left.1,left.2,right.1,right.2,gap,n,top,m,ht]
  intro lt
  have inc : ((i.val:ℝ)+1)*δ ≤ j.val*δ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (show i.val+1≤j.val from lt)) pos.le
  linarith only [left.2,right.1,gap,inc]

theorem adj (hd : 0<d) {δ : ℝ} (pos : 0<δ) (ht : 0<h)
    (eqn : d*δ+h=π) (gap : 2*θ<δ)
    (v : Fin d → ℂ) (w : ℂ)
    (a R : Fin d → ℝ) (b S : ℝ)
    (loc : ∀ i, |a i-(x+h+i.val*δ)|≤θ)
    (vb : |b-x|≤θ)
    (vr : ∀ i, 0<R i) (sr : 0<S)
    (eq : ∀ i, v i=R i • ray (a i)) (ew : w=S • ray b)
    (z : ∀ i, block p d (v i)=0) (zw : block p d w=0)
    (live : ∃ k≤d, p d k≠0) : a ⟨0,hd⟩ = b := by
  by_contra ne
  let start : Fin d := ⟨0,hd⟩
  have band (i) : a i∈Icc (x+i.val*δ-θ) (x+i.val*δ+θ+h) := by
    obtain ⟨l,r⟩ := abs_le.mp (loc i)
    constructor <;> linarith
  have upper (i) : a i∈Icc (x+h+i.val*δ-θ) (x+i.val*δ+θ+h) := by
    obtain ⟨l,r⟩ := abs_le.mp (loc i)
    constructor <;> linarith
  have origin : b∈Icc (x+start.val*δ-θ) (x+start.val*δ+θ+h) := by
    obtain ⟨l,r⟩ := abs_le.mp vb
    simp only [start,Nat.cast_zero,zero_mul,add_zero,mem_Icc]
    constructor <;> linarith
  have cross (i) : transverse w (v i) := by
    rw [ew,eq]
    have q := separated pos ht eqn gap (show start≤ i from Nat.zero_le _) origin (upper i)
    apply transverse_angles sr (vr i) _ q.1
    rcases lt_or_eq_of_le (show start≤ i from Nat.zero_le _) with lt|rfl
    · exact (q.2 lt).ne
    exact Ne.symm ne
  have diff (i j) (u : i<j) : transverse (v i) (v j) := by
    rw [eq,eq]
    have q := separated pos ht eqn gap u.le (band i) (upper j)
    exact transverse_angles (vr i) (vr j) (q.2 u).ne q.1
  let A : Fin (d+1) → ℂ := Fin.cons w v
  have symm {s t : ℂ} (h : transverse s t) : transverse t s := Ne.symm h
  have sep : ∀ i j, i≠j → transverse (A i) (A j) := by
    intro i j u
    induction i using Fin.cases <;> induction j using Fin.cases
    · exact False.elim (u rfl)
    · simpa only [A,Fin.cons_zero,Fin.cons_succ] using cross _
    · simpa only [A,Fin.cons_zero,Fin.cons_succ] using symm (cross _)
    rename_i i j
    simp only [A,Fin.cons_succ]
    exact (lt_or_gt_of_ne (show i≠j from fun e => u (congrArg Fin.succ e))).elim
      (diff i j) (fun t => symm (diff j i t))
  have nz (i) : A i ≠ 0 := by
    have aux (r α : ℝ) (q : 0<r) : r • ray α ≠ 0 :=
      smul_ne_zero q.ne' (fun e => by have t:=unit α; simp [e] at t)
    induction i using Fin.cases with
    | zero => rw [show A 0=w from Fin.cons_zero ..,ew]; exact aux _ _ sr
    | succ j => rw [show A j.succ=v j from Fin.cons_succ ..,eq]; exact aux _ _ (vr j)
  have all (i) : block p d (A i)=0 := by
    induction i using Fin.cases with
    | zero => simpa only [A,Fin.cons_zero] using zw
    | succ j => simpa only [A,Fin.cons_succ] using z j
  obtain ⟨k,hk,found⟩ := live
  exact found (projective hd A nz sep all k hk)

end PolynomialProbe.Robust
