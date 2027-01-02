module

public import PhysicsCAS.CopyPeak

/-! A certificate for the distance uses only rational arithmetic once
the two squared moduli and the proposed endpoints have been supplied. -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
@[expose] public section
noncomputable section
namespace CopyBound.Nearest
open Wave Set

def probe (A B x : ℝ) := 4*B*x*(1+3*x)^2-9*A*(1-x^2)^2
def cost (A B x : ℝ) := min (4*B) (A*shape x)

theorem probe_strict {A B : ℝ} (ha : 0≤A) (hb : 0<B) :
    StrictMonoOn (probe A B) (Icc 0 1) := by
  intro x hx y hy lt
  have q : 0≤x := hx.1
  have m := pow_le_pow_left₀ q lt.le 2
  have l : 0≤1-y^2 := by nlinarith [hy.1,hy.2]
  have weak := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ l
    (sub_le_sub_left m 1) 2) (show 0≤9*A by positivity)
  have st := pow_le_pow_left₀ (show 0≤1+3*x by positivity)
    (show 1+3*x≤1+3*y by linarith) 2
  have strong : 4*B*x*(1+3*x)^2 < 4*B*y*(1+3*y)^2 := by
    have t : 0≤y := hy.1
    exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left lt (by positivity : 0<4*B))
      (by positivity : 0<(1+3*x)^2)).trans_le (mul_le_mul_of_nonneg_left st (by positivity))
  unfold probe
  linarith only [weak,strong]

theorem probe_zero {D N r : ℝ} (h : tilt D N r=0) : probe (D^2) (N^2) (r^2)=0 := by
  unfold probe
  unfold tilt at h
  linear_combination (2*N*r*(1+3*r^2)+3*D*(1-r^4))*h

theorem cost_mono {A B : ℝ} (h : 0≤A) : MonotoneOn (cost A B) (Ici 0) := by
  intro x hx y hy lt
  exact min_le_min le_rfl (mul_le_mul_of_nonneg_left (shape_strict.monotoneOn hx hy lt) h)

def Bracket (A B l u : ℝ) :=
  l∈Icc (0:ℝ) 1 ∧ u∈Icc (0:ℝ) 1 ∧ probe A B l≤0 ∧ 0≤probe A B u

def Minimum (Q : Tensor) (L U : ℝ) :=
  (∀ P : Tensor, Fits P → L≤power (Q-P)) ∧
    ∃ P : Tensor, Fits P ∧ power (Q-P)≤U

variable {A B l u : ℝ}

/-- Universal lower bound and existence of a competing single factor within
the upper bound. Phases can be assigned after the certificate is checked. -/
theorem window (ha : 0<A) (hb : 0<B) (h : Bracket A B l u)
    (d n : ℂ) (da : ‖d‖^2=A) (nb : ‖n‖^2=B) :
    Minimum (family d n) (cost A B l) (cost A B u) := by
  have hd : 0<‖d‖ := by nlinarith [norm_nonneg d]
  have hn : 0<‖n‖ := by nlinarith [norm_nonneg n]
  obtain ⟨r,⟨⟨hr,hi⟩,p⟩,_⟩ := optimum hd hn
  have mid : r^2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg _,by nlinarith⟩
  have z := probe_zero p
  rw [da,nb] at z
  have low := (probe_strict ha.le hb).le_iff_le h.1 mid |>.mp (h.2.2.1.trans_eq z.symm)
  have high := (probe_strict ha.le hb).le_iff_le mid h.2.1 |>.mp (z.le.trans h.2.2.2)
  have k := exact_distance (norm_pos_iff.mp hd) (norm_pos_iff.mp hn) hr p
  rw [minimum hr p,da,nb] at k
  obtain ⟨P,fit,eq⟩ := k.1
  refine ⟨fun Q q => ?_,P,fit,?_⟩
  · exact (cost_mono (B:=B) ha.le h.1.1 mid.1 low).trans (k.2 ⟨Q,q,rfl⟩)
  · exact eq.le.trans (cost_mono ha.le mid.1 h.2.1.1 high)

theorem axial_window (ha : 0<A) (hb : 0<B) (g : 0≤gap A B)
    (d n : ℂ) (da : ‖d‖^2=A) (nb : ‖n‖^2=B) :
    Minimum (family d n) (4*B) (4*B) := by
  have hd : 0<‖d‖ := by nlinarith [norm_nonneg d]
  have hn : 0<‖n‖ := by nlinarith [norm_nonneg n]
  obtain ⟨r,⟨⟨hr,_⟩,p⟩,_⟩ := optimum hd hn
  have v := (criterion hd hn hr p).mpr (by rwa [da,nb])
  have k := exact_distance (norm_pos_iff.mp hd) (norm_pos_iff.mp hn) hr p
  rw [errorSq,best,max_eq_left v,nb,add_sub_cancel_left] at k
  obtain ⟨P,fit,eq⟩ := k.1
  exact ⟨fun Q q => k.2 ⟨Q,q,rfl⟩,P,fit,eq.le⟩

end CopyBound.Nearest
