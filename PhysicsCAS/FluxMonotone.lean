module

public import PhysicsCAS.FluxPath

/-! Exact one-sided corrections to the scaling law. These statements are
conditional on a smooth branch. No existence across folds is inferred. -/
@[expose] public section
noncomputable section
namespace FluxPath
open FluxBalance Set
set_option maxHeartbeats 2000000

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
variable {s : A → State} {K : A → ℝ} {g : ℝ → ℝ} {y : ℝ → A}
variable {a b c t dg : ℝ}

theorem inverse (ht : 0<t) (h : Regular s K (fun u => c/u) y t) :
    HasDerivAt (onPath s K (fun u => c/u) y)
      (K (y t)*(here s (fun u => c/u) y t).drift/t) t := by
  have d := response ht h ((hasDerivAt_const t c).fun_div (hasDerivAt_id' t) ht.ne')
  rw [FluxBalance.split (balanced h.valid h.fixed)]
  convert d using 1
  simp only [State.pressure,here,vary]
  field_simp
  ring

theorem growth (ht : 0<t) (h : Regular s K (fun u => c/u) y t) :
    ∃ d, HasDerivAt (onPath s K (fun u => c/u) y) d t ∧
      t*d < ((14:ℕ):ℝ)*onPath s K (fun u => c/u) y t := by
  have pos := h.pos
  have e := strict h.valid (balanced h.valid h.fixed)
  refine ⟨_, inverse ht h, ?_⟩
  change t*(_/t) < ((14:ℕ):ℝ)*(K (y t)*(here s (fun u => c/u) y t).E)
  rw [mul_div_cancel₀ _ ht.ne']
  norm_num
  linarith [mul_lt_mul_of_pos_left e pos]

theorem falling (ha : 0<a) (hab : a<b) (h : ∀ t ∈ Icc a b, Regular s K (fun u => c/u) y t) :
    onPath s K (fun u => c/u) y b/b^14 < onPath s K (fun u => c/u) y a/a^14 := by
  let f := fun t => onPath s K (fun u => c/u) y t/t^14
  have d (t : ℝ) (ht : t ∈ Icc a b) : ∃ r < (0:ℝ), HasDerivAt f r t := by
    obtain ⟨_,hd,hs⟩ := growth (ha.trans_le ht.1) (h t ht)
    exact MonotoneBranch.scaleSlope (ha.trans_le ht.1) hd hs
  have anti : StrictAntiOn f (Icc a b) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_ ?_
    · intro t ht
      obtain ⟨_,_,hd⟩ := d t ht
      exact hd.continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨_,hr,hd⟩ := d t (interior_subset ht)
      rwa [hd.deriv]
  exact anti (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab

theorem noReturn (ha : 0<a) (hab : a<b) (h : ∀ t ∈ Icc a b, Regular s K (fun u => c/u) y t)
    (e : onPath s K (fun u => c/u) y a ≤ 0) :
    onPath s K (fun u => c/u) y b < 0 := by
  by_contra! hb
  have p : 0 < b := ha.trans hab
  exact (falling ha hab h).not_ge
    ((div_nonpos_of_nonpos_of_nonneg e (by positivity)).trans (div_nonneg hb (by positivity)))

theorem rising (ha : 0<a) (hab : a<b) (h : ∀ t ∈ Icc a b, Regular s K (fun _ => c) y t) :
    onPath s K (fun _ => c) y a < onPath s K (fun _ => c) y b := by
  let f := onPath s K (fun _ => c) y
  let d (t : ℝ) := K (y t)*(2*(here s (fun _ => c) y t).H)/t
  have diff (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt f (d t) t := by
    simpa [f,d] using response (ha.trans_le ht.1) (h t ht) (hasDerivAt_const t c)
  obtain ⟨z,hz,e⟩ := exists_hasDerivAt_eq_slope f d hab
    (fun t ht => (diff t ht).continuousAt.continuousWithinAt)
    (fun t ht => diff t ⟨ht.1.le,ht.2.le⟩)
  have hx := h z ⟨hz.1.le,hz.2.le⟩
  have dp : 0 < d z := div_pos (mul_pos hx.pos (mul_pos (by norm_num)
    hx.valid.2.2.1)) (ha.trans hz.1)
  rw [e] at dp
  rw [lt_div_iff₀ (sub_pos.mpr hab),zero_mul] at dp
  exact sub_pos.mp dp

/-- Relative change of G at a zero, using signed G. -/
theorem retune (ht : 0<t) (h : Regular s K g y t) (hg : HasDerivAt g dg t)
    (hz : onPath s K g y t = 0) (hd : HasDerivAt (onPath s K g y) 0 t) :
    g t ≠ 0 ∧ -1 < t*dg/g t ∧ t*dg/g t < 0 := by
  change K (y t)*(here s g y t).E = 0 at hz
  have hh := h.valid.2.2.1
  have p := (zero h.valid (balanced h.valid h.fixed)
    ((mul_eq_zero.mp hz).resolve_left h.pos.ne')).1
  have E := (response ht h hg).unique hd
  have eq := (mul_eq_zero.mp ((div_eq_zero_iff.mp E).resolve_right ht.ne')).resolve_left h.pos.ne'
  have hp : 0 < (here s g y t).pressure := by linarith
  have ng : g t ≠ 0 := by
    intro z
    unfold State.pressure at hp
    rw [show (here s g y t).G = 0 from z] at hp
    linarith
  have k : t*dg/g t*(here s g y t).pressure = -2*(here s g y t).H := by
    unfold State.pressure
    rw [show (here s g y t).G = g t from rfl]
    field_simp
    linarith
  exact ⟨ng, (mul_lt_mul_iff_left₀ hp).mp (by rw [k]; linarith),
    (mul_lt_mul_iff_left₀ hp).mp (by rw [k]; linarith)⟩

end FluxPath
