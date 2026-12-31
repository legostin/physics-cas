module

public import PhysicsCAS.Rescale

/-! A two-sided comparison for a tilted plane inside a positive sum.
Only summability at the initial geometry is used. -/
@[expose] public section
noncomputable section
namespace WindingTrial
open ScaleOrbit Real
set_option maxHeartbeats 1900000

structure Block where
  N : ℝ
  A : ℝ
  B : ℝ

def Block.r (v : Block) := v.N+v.A^2+v.B^2
def shift (σ t : ℝ) := σ*(t^3-1/t^3)

def Block.trial (v : Block) (σ t : ℝ) :=
  t^4*v.N+((v.A+shift σ t*v.B)^2+v.B^2)/t^2

theorem sandwich (v : Block) {σ t : ℝ} (hs : σ=1 ∨ σ= -1) (ht : 1 ≤ t) (hn : 0 ≤ v.N) :
    v.r ≤ t^8*v.trial σ t ∧ v.trial σ t ≤ t^4*v.r := by
  have hp : 0<t := zero_lt_one.trans_le ht
  have a := sub_nonneg.mpr (one_le_pow₀ ht : 1 ≤ t^6)
  have b := sub_nonneg.mpr (one_le_pow₀ ht : 1 ≤ t^12)
  have lo : t^8*v.trial σ t - v.r =
      (t^12-1)*v.N+(t^6-1)*(v.A+σ*t^3*v.B)^2 := by
    unfold Block.r Block.trial shift
    rcases hs with rfl|rfl <;> field_simp <;> ring
  have hi : t^4*v.r-v.trial σ t =
      (t^6-1)*(v.A-σ*v.B/t^3)^2/t^2 := by
    unfold Block.r Block.trial shift
    rcases hs with rfl|rfl <;> field_simp <;> ring
  constructor
  · rw [←sub_nonneg,lo]
    exact add_nonneg (mul_nonneg b hn) (mul_nonneg a (sq_nonneg _))
  · rw [←sub_nonneg,hi]
    exact div_nonneg (mul_nonneg a (sq_nonneg _)) (sq_nonneg _)

def weight (x : ℝ) := 1 / (√x)^11

theorem compare {u v t : ℝ} (ht : 0<t) (h : v ≤ t^2*u) (hv : 0<v) :
    weight u / t^11 ≤ weight v := by
  have r := sqrt_le_sqrt h
  rw [sqrt_mul (sq_nonneg _),sqrt_sq ht.le] at r
  have b := pow_le_pow_left₀ (sqrt_nonneg _) r 11
  rw [mul_pow,mul_comm] at b
  unfold weight
  rw [div_div]
  exact one_div_le_one_div_of_le (by positivity) b

variable {ι : Type*} (f : ι → Block)

def total := ∑' i, weight (f i).r
def after (σ t : ℝ) := ∑' i, weight ((f i).trial σ t)

def Regular : Prop := (∀ i, 0 ≤ (f i).N ∧ 0 < (f i).r) ∧
    Summable (fun i => weight (f i).r)

theorem comparison (h : Regular f) {σ t : ℝ} (hs : σ=1 ∨ σ= -1) (ht : 1 ≤ t) :
    Summable (fun i => weight ((f i).trial σ t)) ∧ total f / t^22 ≤ after f σ t ∧
    after f σ t ≤ t^44*total f := by
  have hp : 0<t := zero_lt_one.trans_le ht
  have both (i : ι) : weight (f i).r/t^22 ≤ weight ((f i).trial σ t) ∧
      weight ((f i).trial σ t) ≤ t^44*weight (f i).r := by
    obtain ⟨hn,hr⟩ := h.1 i
    obtain ⟨a,b⟩ := sandwich _ hs ht hn
    have e : 0 < (f i).trial σ t :=
      pos_of_mul_pos_right (hr.trans_le a) (by positivity)
    rw [show t^8 = (t^4)^2 by ring] at a
    rw [show t^4 = (t^2)^2 by ring] at b
    have lo := compare (pow_pos hp 2) b e
    have hi := compare (pow_pos hp 4) a hr
    rw [←pow_mul] at lo hi
    exact ⟨lo,(div_le_iff₀' (by positivity)).mp hi⟩
  have hi := h.2.mul_left (t^44)
  have g : Summable (fun i => weight ((f i).trial σ t)) :=
    Summable.of_nonneg_of_le (fun i => by unfold weight; positivity)
      (fun i => (both i).2) hi
  have a := Summable.tsum_le_tsum (fun i => (both i).1) (h.2.div_const _) g
  have b := Summable.tsum_le_tsum (fun i => (both i).2) g hi
  rw [tsum_div_const] at a
  rw [tsum_mul_left] at b
  exact ⟨g,a,b⟩

end WindingTrial
