module

public import PhysicsCAS.ProbeSpacing

/-! A regular projective grid of d*q+1 directions. Any allowed angular
shift is less than half of q grid spacings. A nonzero homogeneous test
would force equal directions in q consecutive steps. The two endpoints
are too far apart for this. No wrapping on the grid is needed. -/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace PolynomialProbe.Robust
open Real
variable {d q : ℕ} {θ : ℝ}

def mesh (n : ℕ) (i : Fin n) := ray (i.val*sector n)

/-- No nonzero homogeneous block of order d can explain all the readings
after a displacement of at most ρ about each listed direction. -/
def shield {ι : Type} (d : ℕ) (ρ : ℝ) (v : ι → ℂ) : Prop :=
  ∀ p : Coeff, ∀ e : ι → ℂ, (∀ i, ‖e i‖≤ρ) →
    (∀ i, block p d (v i+e i)=0) → ∀ k≤d, p d k=0

theorem mesh_shield (hd : 0<d) (ht : 0≤θ) (short : θ<π/2)
    (gap : 2*θ<q*sector (d*q+1)) :
    shield d (sin θ) (mesh (d*q+1)) := by
  intro p e he zero k hk
  by_contra ne
  let n := d*q+1
  let h := sector n
  have hh : 0<h := (width (Nat.succ_pos _)).1
  have pos : 0<q*h := lt_of_le_of_lt (by positivity : 0≤2*θ) gap
  have eqn : (d:ℝ)*(q*h)+h=π := by
    have v : (↑(d*q+1):ℝ)*h=π := (width (Nat.succ_pos _)).2
    push_cast at v
    linarith only [v]
  have last : q<n := Nat.lt_succ_of_le (by simpa using Nat.mul_le_mul_right q hd)
  let z := fun i : Fin n => mesh n i + e i
  have locate (i : Fin n) :
      ∃ r α : ℝ, 0<r ∧ |α-i.val*h|≤θ ∧ z i=r • ray α := uncertainty ht short _ (he i)
  choose R A rad close eq using locate
  let first : Fin n := ⟨0,Nat.succ_pos _⟩
  have lock (j : ℕ) (hj : j≤q) : A first=A ⟨j,hj.trans_lt last⟩ := by
    induction j with
    | zero => rfl
    | succ j ih =>
      let w : Fin n := ⟨j,by omega⟩
      let idx : Fin d → Fin n := fun i => ⟨j+1+i.val*q,by
        have u := Nat.mul_le_mul_right q i.isLt
        rw [Nat.succ_mul] at u
        unfold n; omega⟩
      have band (i : Fin d) : |A (idx i)-(j*h+h+i.val*(q*h))|≤θ := by
        have u : ((idx i).val:ℝ)*h=j*h+h+i.val*(q*h) := by
          simp only [idx,Nat.cast_add,Nat.cast_one,Nat.cast_mul]
          ring
        rw [←u]
        exact close _
      have same := adj hd pos hh eqn gap (z ∘ idx) (z w) (A ∘ idx) (R ∘ idx)
        (A w) (R w) band (close w) (fun i => rad _) (rad w) (fun i => eq _) (eq w)
        (fun i => zero (idx i)) (zero w) ⟨k,hk,ne⟩
      have at0 : idx ⟨0,hd⟩=⟨j+1,hj.trans_lt last⟩ := by ext; simp [idx]
      rw [Function.comp_apply,at0] at same
      exact (ih (by omega)).trans same.symm
  have l := close first
  rw [lock q le_rfl] at l
  have r := close ⟨q,last⟩
  simp only [first,Nat.cast_zero,zero_mul,sub_zero] at l
  change 2*θ<q*h at gap
  linarith only [(abs_le.mp l).2,(abs_le.mp r).1,gap]

theorem mesh_data (hd : 0<d) (gap : 2*θ<sector d) :
    ∃ q : ℕ, 2*θ<q*sector (d*q+1) := by
  have u := (lt_div_iff₀ (by positivity : (0:ℝ)<d)).mp gap
  obtain ⟨q,b⟩ := exists_nat_gt (2*θ/(π-2*θ*d))
  refine ⟨q,?_⟩
  unfold sector
  rw [←mul_div_assoc,lt_div_iff₀ (by positivity)]
  push_cast
  linarith only [(div_lt_iff₀ (sub_pos.mpr u)).mp b]

end PolynomialProbe.Robust
