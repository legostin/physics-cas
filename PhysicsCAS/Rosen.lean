module

public import PhysicsCAS.RosenMotion

/-! Repeated waves in a single, fixed endpoint frame. The exact internal
readout is a polynomial in x = sin² s. -/
@[expose] public section
noncomputable section
namespace Rosen
open Real Set Axis
set_option maxHeartbeats 2400000

def harmonic (x : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => x
  | n+2 => 2*x+2*harmonic x (n+1)-4*x*harmonic x (n+1)-harmonic x n

theorem shift (x y : ℝ) :
    sin (y+x)^2=2*sin x^2+2*sin y^2-4*sin x^2*sin y^2-sin (y-x)^2 := by
  rw [sin_add,sin_sub]
  linear_combination 2*sin y^2*sin_sq_add_cos_sq x + 2*sin x^2*sin_sq_add_cos_sq y

theorem unfoldClock (s : ℝ) (n : ℕ) : clock n s=harmonic (sin s^2) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [clock,harmonic]
  | one => simp [clock,harmonic]
  | more k a b =>
    rw [harmonic,←a,←b]
    unfold clock
    have u : ((↑(k+2):ℝ)*s) = (↑(k+1):ℝ)*s+s := by push_cast; ring
    have v : ((↑(k+1):ℝ)*s)-s=k*s := by push_cast; ring
    rw [u,shift,v]

def sample (d : ℝ → ℝ) (n : ℕ) (x : ℝ) := 1-(n:ℝ)^2*strain d (harmonic x n)

variable {p d q r a : ℝ → ℝ} {c M m : ℝ} {n : ℕ}

/-- All positive repetition counts, including the last one when its
electromagnetic field has zeros. -/
theorem cutoff (h : Envelope p d q c M) (N : ℕ) (hm : 0<M)
    (lo : (N:ℝ)^2*M≤1) (hi : 1<((N:ℝ)+1)^2*M) (hn : 0<n) :
    (∃ e, Solution (profile p n) (slope d n) e) ↔ n≤N := by
  rw [threshold h hn]
  constructor
  · intro t
    by_contra! bad
    have u : (N:ℝ)+1≤n := by exact_mod_cast bad
    exact hi.not_ge ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) u 2)
      hm.le).trans t)
  · intro t
    have u : (n:ℝ)≤N := by exact_mod_cast t
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) u 2) hm.le).trans lo

def Outcome (p d : ℝ → ℝ) (m : ℝ) (n : ℕ) : Prop :=
  (∃ e, Solution (profile p n) (slope d n) e) ∧
  (∀ z, data area (profile p n) z π=data area (phase p) z π) ∧
  profile p n 0=0 ∧ profile p n π=0 ∧ slope d n 0=0 ∧ slope d n π=0 ∧
  mean (profile p n) (slope d n)=1-(n:ℝ)^2*m ∧
  ∀ s, signal (profile p n) (slope d n) s=sample d n (sin s ^ 2)

theorem allCounts (h : Envelope p d q c M) (ha : Average d r a m)
    (hn : 0<n) (ok : (n:ℝ)^2*M≤1) : Outcome p d m n := by
  obtain ⟨e,sol,u,t,g⟩ := effect h ha hn ok
  obtain ⟨a,b,c,y⟩ := fixedEnds h n
  refine ⟨⟨e,sol⟩,t,a,b,c,y,u,fun s => ?_⟩
  rw [g,unfoldClock,sample]

/-- Joint prediction for the whole neutral beam, in the same coordinates
at entry and exit. This includes the affine time of flight. -/
theorem crossing (h : Outcome p d m n) {z : Launch} (hz : z.L≠0) :
    Trajectory (profile p n) (slope d n) z ∧
    data area (profile p n) z π=data area (phase p) z π ∧
    tangent z (radius 0) (profile p n 0)=tangent z (radius 0) 0 ∧
    tangent z (radius π) (profile p n π)=tangent z (radius π) 0 := by
  obtain ⟨e,sol⟩ := h.1
  exact ⟨trajectory sol hz,h.2.1 z,by rw [h.2.2.1],by rw [h.2.2.2.1]⟩

theorem stage {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    ∃ s ∈ Icc (0:ℝ) π, sin s ^ 2=x ∧ sin (π-s) ^ 2=x := by
  obtain ⟨s,t,u⟩ := hits hx (n:=1) (by decide)
  simp only [clock,Nat.cast_one,one_mul] at u
  exact ⟨s,t,u,by rw [sin_pi_sub,u]⟩

/-- Ricci focusing along a crossing ray or massive trajectory, normalized
by its affine velocity in the optical clock. -/
def observed (w d : ℝ → ℝ) (z : Launch) (s : ℝ) :=
  let u := tangent z (radius s) (w s)
  (sum4 fun i => sum4 fun j => ricci (gamma w d) s i j*u i*u j) *
    area s^2 / (2*z.L^2)

theorem focusing {w d e : ℝ → ℝ} (h : Solution w d e) {z : Launch} (hz : z.L≠0)
    (s : ℝ) : observed w d z s=signal w d s := by
  have := (lapse s).1
  have all (i j : Axis) :
      ricci (gamma w d) s i j=radiation (2*(rate s^2-(rate s^2-1)-d s^2)) i j :=
    curvature w (lapse s).2.2 (h.strainRegular s).hasDerivAt i j
  simp [observed,signal,area,sum4,all,radiation,tangent]
  field_simp

theorem prediction (h : Outcome p d m n) {z : Launch} (hz : z.L≠0) (s : ℝ) :
    observed (profile p n) (slope d n) z s=sample d n (sin s^2) := by
  obtain ⟨e,sol⟩ := h.1
  rw [focusing sol hz,h.2.2.2.2.2.2.2]

theorem distinct {l : ℕ} (u : Outcome p d m n) (v : Outcome p d m l)
    (pos : 0<m) (h : n<l) :
    (∀ z, data area (profile p n) z π=data area (profile p l) z π) ∧
    mean (profile p l) (slope d l)<mean (profile p n) (slope d n) := by
  refine ⟨fun z => (u.2.1 z).trans (v.2.1 z).symm,?_⟩
  rw [u.2.2.2.2.2.2.1,v.2.2.2.2.2.2.1]
  have hl : (n:ℝ)<l := by exact_mod_cast h
  exact sub_lt_sub_left (mul_lt_mul_of_pos_right
    (pow_lt_pow_left₀ hl (by positivity) (by decide : 2≠0)) pos) _

theorem separation {x y error : ℝ} :
    (∃ z, |z-x|≤error ∧ |z-y|≤error) ↔ |x-y|≤2*error := by
  simp only [abs_le]
  constructor
  · rintro ⟨z,⟨a,b⟩,c,d⟩
    constructor <;> linarith
  · rintro ⟨a,b⟩
    refine ⟨(x+y)/2,⟨?_,?_⟩,?_,?_⟩ <;> linarith

/-- Three sorted readings have just two adjacent gaps. -/
theorem adjacent (a b c : ℝ) (u : 0<a-b) (v : 0<b-c) :
    min |a-b| (min |a-c| |b-c|) = min (a-b) (b-c) := by
  rw [abs_of_pos u,abs_of_pos v,abs_of_pos (show 0<a-c by linarith)]
  rw [min_eq_right (show b-c≤a-c by linarith)]

/-- A local crossing plus a cover of the exterior makes an exact
global decision. The peak itself need not be rational. -/
theorem isolatedPeak {f g score : ℝ → ℝ} {l r a b x : ℝ}
    (hl : l≤a) (hr : b≤r) (hx : x ∈ Icc a b)
    (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (up : StrictMonoOn f (Icc a b)) (dn : StrictAntiOn g (Icc a b))
    (left : f a<g a) (right : g b<f b)
    (region : ∀ t ∈ Icc a b, score t=min (f t) (g t))
    (exterior : ∀ t ∈ Icc l r, t≤a ∨ b≤t → score t<score x) :
    ∃ z ∈ Ioo a b, z ∈ Ioo l r ∧ f z=g z ∧ score z=f z ∧
      (∀ t ∈ Icc a b, f t=g t → t=z) ∧
      ∀ t ∈ Icc l r, t≠z → score t<score z := by
  have h : a≤b := hx.1.trans hx.2
  obtain ⟨z,hz,e⟩ := intermediate_value_Icc h (hf.sub hg)
    (show 0 ∈ Icc (f a-g a) (f b-g b) from
      ⟨sub_nonpos.mpr left.le,sub_nonneg.mpr right.le⟩)
  have eq : f z=g z := sub_eq_zero.mp e
  have best : score z=f z := by rw [region z hz,eq,min_self]
  have peak (t) (ht : t ∈ Icc a b) (ne : t≠z) : score t<score z := by
    rw [region t ht,best]
    rcases ne.lt_or_gt with u|u
    · exact lt_of_le_of_lt (min_le_left _ _) (up ht hz u)
    · rw [eq]
      exact lt_of_le_of_lt (min_le_right _ _) (dn hz ht u)
  have bound : score x≤score z := by
    rcases eq_or_ne x z with y | y
    · rw [y]
    exact (peak x hx y).le
  have hz' : z ∈ Ioo a b :=
    ⟨lt_of_le_of_ne hz.1 (fun ez => left.ne (ez.symm ▸ eq)),
     lt_of_le_of_ne hz.2 (fun ez => right.ne (ez ▸ eq.symm))⟩
  refine ⟨z,hz',⟨hl.trans_lt hz'.1,hz'.2.trans_le hr⟩,eq,best,?_,?_⟩
  · intro t ht et
    by_contra bad
    rcases lt_or_gt_of_ne bad with u|u
    · linarith [up ht hz u,dn ht hz u]
    · linarith [up hz ht u,dn hz ht u]
  · intro t ht ne
    by_cases k : t ∈ Icc a b
    · exact peak t k ne
    have y : t≤a ∨ b≤t := by
      by_contra! q
      exact k ⟨q.1.le,q.2.le⟩
    exact (exterior t ht y).trans_le bound

end Rosen
