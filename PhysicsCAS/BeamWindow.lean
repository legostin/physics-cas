module

public import PhysicsCAS.BeamCuts

/-! Keep both curvature and field amplitude as small as required after compression into an arbitrary gap of the observation schedule. -/
@[expose] public section
noncomputable section
namespace Beam
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 2300000

variable {a b D : ℝ} {k E : ℝ → ℝ} {M : Pulse.Mat}

theorem within {s : ℝ} (r : Beam.flat k a b) (j : k s≠0) : s ∈ Ioo a b := by
  by_contra x
  rw [mem_Ioo,not_and_or] at x
  exact j (r _ (by rcases x with x|x <;> [left;right] <;> linarith))

namespace Gap
variable (h : Gap a b)
include h

theorem propagate (ha : 0<D) (z : Light k E (D*scale a b^2)) :
    Light (compress a b k) (squeeze a b E) D := by
  intro t
  obtain ⟨p,q,r⟩ := z (localTime a b t)
  have m := h.ratio.1
  have j : scale a b^2≤scale a b := by nlinarith [h.ratio.2]
  rw [compress,squeeze,abs_div,abs_div,abs_of_pos m,abs_of_pos (pow_pos m 2),div_pow]
  exact ⟨(div_lt_iff₀ (pow_pos m 2)).mpr p,(div_lt_iff₀ m).mpr
    (q.trans_le (mul_le_mul_of_nonneg_left j ha.le)),(div_lt_iff₀ (pow_pos m 2)).mpr r⟩

theorem exteriorFlat (r : Beam.flat k a b) : Beam.flat k 0 4 := by
  intro t ht
  rcases ht with l|l
  · exact r _ (.inl (l.trans h.lo))
  exact r _ (.inr (h.hi.trans l))

theorem zoomed (hD : 0<D) (m : Twins k E M)
    (z : Light k E ((min D (1/64))*scale a b^2)) :
    Hidden a b D (compress a b k) (squeeze a b E) := by
  let K := compress a b k
  let F := squeeze a b E
  have ht := h.ratio.1
  have y := h.propagate (lt_min hD (by norm_num : (0:ℝ)<1/64)) z
  have l : Beam.flat K a b := h.flat (kFlat m)
  have r : Beam.flat F a b := by
    intro t o
    rw [show F t=E (localTime a b t)/scale a b from rfl,
      (m.em.outside _ (h.exterior o)).2.2,zero_div]
  have i := m.grav.right
  have j := m.em.smooth
  have ks : ContDiff ℝ ∞ K := by unfold K compress localTime; fun_prop
  have fs : ContDiff ℝ ∞ F := by unfold F squeeze localTime; fun_prop
  have g : Brinkmann.Geometry (-K) K 0 := by
    refine geometry ks.neg ks contDiff_const (fun t => by simp) ?_
    intro t e
    simp [h.exteriorFlat l _ e]
  have em : Brinkmann.Geometry (intensity F) (intensity F) F := by
    refine geometry (fs.pow 2) (fs.pow 2) fs (fun t => by unfold intensity;ring) ?_
    intro t e
    simp [intensity,h.exteriorFlat r _ e]
  have p (t : ℝ) : |K t|≤1/64 := ((y t).1.le.trans (min_le_right _ _))
  have q (t : ℝ) : |intensity F t|≤1/64 := by
    rw [intensity,abs_of_nonneg (sq_nonneg _)]
    exact (y t).2.2.le.trans (min_le_right _ _)
  have A : ∃ t ∈ Ioo a b, K t≠0 := by
    obtain ⟨s,o⟩ := m.gravity
    have k : K (atTime a b s)≠0 := by
      unfold K compress
      rw [h.inverse]
      exact div_ne_zero o (pow_ne_zero _ ht.ne')
    exact ⟨_,within l k,k⟩
  have B : ∃ t ∈ Ioo a b, F t≠0 := by
    obtain ⟨s,o⟩ := m.light
    have k : F (atTime a b s)≠0 := by
      unfold F squeeze
      rw [h.inverse]
      exact div_ne_zero o ht.ne'
    exact ⟨_,within r k,k⟩
  exact ⟨h,g,em,A,B,fun t => ⟨((y t).1.trans_le (min_le_left _ _)),
      (y t).2.1.trans_le (min_le_left _ _),(y t).2.2.trans_le (min_le_left _ _)⟩,l,r,
    noConjugate (smallParallel g.left.continuous (fun t => by simpa using p t)),
    noConjugate (smallParallel g.right.continuous p),
    noConjugate (smallParallel em.left.continuous q),
    launch g,launch em,fun _ i s => compressed h m i s⟩

theorem hide (hD : 0<D) : ∃ k E, Hidden a b D k E := by
  obtain ⟨k,E,M,m,_,z⟩ := weak (mul_pos (lt_min hD (by norm_num : (0:ℝ)<1/64))
    (sq_pos_of_pos h.ratio.1))
  exact ⟨_,_,h.zoomed hD m z⟩

end Gap
end Beam
