module

public import PhysicsCAS.PlaneEnergy

/-! A pressure matrix whose positivity follows from local minimality
against one-sided contractions of the two-dimensional fibre. -/
@[expose] public section
noncomputable section
namespace PlaneContraction
open ScaleOrbit FluxBalance LeadingFields WindingTrial CeilingBudget Filter Topology OddLattice
set_option maxHeartbeats 2600000

def profile (s : State) (k t : ℝ) := envelope s (first t) (second k t) (offset k t)

def response (s : State) (k : ℝ) :=
  gap s.terms+2*A s.terms+X s+s.terms.C+s.E/2+
  k^2*(M s+s.E/2)+2*k*shear s

theorem zero (s : State) (hb : s.b=0) (k : ℝ) : profile s k 0 = 0 := by
  simp [profile,envelope,first,second,offset,energy s hb]
  ring

theorem derivative (s : State) (hb : s.b=0) (k : ℝ) :
    HasDerivAt (profile s k) (4*response s k) 0 := by
  obtain ⟨df,dg,dh⟩ := derivs k
  have a := df.fun_mul dg
  have b := (((((df.fun_pow 2).const_mul s.a).sub_const s.l).fun_pow 2).div_const
    4).add_const (X s+s.terms.C)
  have d := (((b.fun_mul (dg.fun_pow 2)).fun_add ((a.fun_pow 2).const_mul
    (s.H-s.D))).fun_add ((((df.fun_pow 2).mul_const (M s)).fun_add
    ((df.fun_mul dh).const_mul (2*shear s))).fun_add ((dh.fun_pow 2).const_mul (bendCost s)))).fun_sub
      ((a.fun_pow 3).const_mul s.E)
  convert d using 1
  · funext t
    simp only [profile,envelope,detune]
    ring
  · rw [response,energy s hb]
    norm_num [first,second,offset,detune,gap,A,State.terms]
    ring

variable {v : Point} {a c : ℝ}

theorem tangent (h : Periods v) (hc : 0 ≤ c) (hd : v.D=c*sumAt (grid a) v)
    (hb : v.b=0) (hm : Slice (grid a) c v) (k : ℝ) :
    0 ≤ response (ofPoint v) k := by
  have e : coords (along v k 0)=coords v := by simp [along,coords,point,second,first,offset]
  have ht := pull (along v k) hd hm (fun _ => rfl) e (by
    simp only [coords,along,point,second,first,offset]
    fun_prop (disch := norm_num)) (fun _ => ⟨rfl,rfl,rfl⟩)
  have f : ∀ᶠ t in 𝓝 (0:ℝ), 0<first t :=
    (derivs k).1.continuousAt.eventually (Ioi_mem_nhds (by norm_num [first] : 0<first 0))
  have g : ∀ᶠ t in 𝓝 (0:ℝ), 0<second k t :=
    (derivs k).2.1.continuousAt.eventually (Ioi_mem_nhds (by norm_num [second,first] : 0<second k 0))
  have r : 0 ≤ 4*response (ofPoint v) k := by
    apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp
      (derivative (ofPoint v) hb k)).2
    filter_upwards [(ht.and (f.and g)).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin]
        with t hy ht'
    obtain ⟨hx,hf,hg⟩ := hy
    have ht₀ : 0 ≤ t := (show 0<t from ht').le
    let d := c*sumAt (grid a) (along v k t)
    have bound : (ofPoint v).D ≤ d :=
      hd.trans_le (mul_le_mul_of_nonneg_left (sumBound h a k t ht₀ hf hg) hc)
    rw [slope_def_field,zero (ofPoint v) hb,sub_zero,sub_zero]
    refine div_nonneg (majorant hb _ _ _ d hf hg bound ?_) ht₀
    change v.inner/v.volume ≤ (point v (first t) (second k t) (offset k t) d).inner /
        (point v (first t) (second k t) (offset k t) 0).volume at hx
    rw [volEq,mul_comm v.volume,← div_div,← FluxBalance.recover v h.2.2.2.2.1,
      ← FluxBalance.recover _ (mul_pos hf h.2.2.2.2.1),commute] at hx
    exact (div_le_div_iff_of_pos_right (vol h)).mp hx
  linarith

end PlaneContraction
