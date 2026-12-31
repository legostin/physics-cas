module

public import PhysicsCAS.LeadingFields

/-! Every path hypothesis follows from a single local minimum. -/
@[expose] public section
noncomputable section
namespace LeadingFields
open ScaleOrbit FluxBalance WindingTrial Filter Topology Real
set_option maxHeartbeats 2600000

variable {ι : Type*} {f : ι → Mode} {c : ℝ} {v : Point}

theorem orbital (h : Periods v) (hd : v.D=c*sumAt f v) (hm : Slice f c v) :
    Dilation.PhysicalMin v := by
  let p := fun x : ℝ × ℝ × ℝ => v.scale x.1 x.2.1 x.2.2
  have e : p (1,1,1) = v := by simp [p,Point.scale]
  have ht := pull (a:=(1,1,1)) p hd hm (fun _ => rfl) (congrArg coords e)
    (by simp only [coords,p,Point.scale]; fun_prop (disch := norm_num))
    (fun _ => ⟨rfl,rfl,rfl⟩)
  have hi : ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (1,1,1), 0<x.1 :=
    continuous_fst.continuousAt.eventually (Ioi_mem_nhds (show (0:ℝ)<1 by norm_num))
  have hj : ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (1,1,1), 0<x.2.1 :=
    (continuous_fst.comp continuous_snd).continuousAt.eventually
      (Ioi_mem_nhds (show (0:ℝ)<1 by norm_num))
  have hs : ∀ᶠ x : ℝ × ℝ × ℝ in 𝓝 (1,1,1), 0<x.2.2 :=
    (continuous_snd.comp continuous_snd).continuousAt.eventually
      (Ioi_mem_nhds (show (0:ℝ)<1 by norm_num))
  filter_upwards [ht,hi,hj,hs] with x hx i j s
  have d : c*sumAt f (p x)=(p x).D := by
    simp only [p,scales]
    change c*(sumAt f v/x.2.2^22)=v.D/x.2.2^22
    rw [hd,mul_div_assoc]
  rw [d] at hx
  change v.inner/v.volume ≤ (p x).inner/(p x).volume at hx
  have ht' : (p x).volume = v.volume*x.2.2^20/(x.1*x.2.1) :=
    (eq_div_iff (by positivity)).mpr (ScaleOrbit.volume v i j)
  have hv := vol h
  rw [ht'] at hx
  have eq : (p x).inner/(v.volume*x.2.2^20/(x.1*x.2.1)) =
      (x.1*x.2.1/x.2.2^20*(p x).inner)/v.volume := by field_simp
  rw [eq] at hx
  change 1*1/(1:ℝ)^20*(p (1,1,1)).inner ≤ _
  rw [e]
  simpa only [one_pow,one_mul,div_one] using (div_le_div_iff_of_pos_right hv).mp hx

theorem well (h : Periods v) (hd : v.D=c*sumAt f v) (hm : Minimum f c v) :
    Well (ofPoint v) := by
  have a := shearTest h hd hm
  refine ⟨?_,?_,?_,?_⟩
  · rw [agree v h.2.2.2.2.1]
    exact Dilation.pullback (orbital h hd (IsLocalMin.isLocalMinOn hm _))
  · exact IsLocalMin.comp_continuous (g:=fun x : ℝ => (x,v.dy,v.b))
      (b:=v.dx) a (by fun_prop)
  · exact IsLocalMin.comp_continuous (g:=fun y : ℝ => (v.dx,y,v.b))
      (b:=v.dy) a (by fun_prop)
  · exact IsLocalMin.comp_continuous (g:=fun b : ℝ => (v.dx,v.dy,b))
      (b:=v.b) a (by fun_prop)

theorem winding (h : Periods v) (hd : v.D=c*sumAt f v) (hm : Slice f c v) :
    localTest f v c := by
  intro σ _
  let p := fun t : ℝ => move v σ t 0
  have e : coords (p 1)=coords v := by simp [p,coords,move,shift]
  have ht := pull p hd hm (fun _ => rfl) e (by
    simp only [coords,p,move,shift]
    fun_prop (disch := norm_num)) (fun _ => ⟨rfl,rfl,rfl⟩)
  filter_upwards [ht.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t a b
  have h₁ : 0<t := zero_lt_one.trans b
  have hv := vol h
  change v.inner/v.volume ≤
    (move v σ t (c*sumAt f (p t))).inner/(move v σ t 0).volume at a
  rw [WindingTrial.volume v σ t 0 h₁,mul_comm v.volume,← div_div] at a
  exact (div_le_div_iff_of_pos_right hv).mp a

theorem limit {n : ℝ} (hn : 48<n) (cert : EnergyLimit.Positive n)
    (h : Periods v) (hc : 0 ≤ c) (hd : v.D=c*sumAt f v)
    (hz : ∀ i, (f i).z ≠ 0) (hs : Summable (fun i => weight (block v (f i)).r))
    (hm : Minimum f c v) (he : 0<v.inner) :
    n*v.inner < v.D := by
  have b := well h hd hm
  have w := winding h hd (IsLocalMin.isLocalMinOn hm _)
  obtain ⟨hx,hy,hu,hv,hf,_,ht⟩ := h
  exact EnergyLimit.boundAt hn cert f hc ht hf hz hs hd (valid hx hy hu hv hf ht) b w he

theorem sliceLimit {n : ℝ} (hn : 48<n) (cert : EnergyLimit.Positive n)
    (h : Periods v) (hc : 0 ≤ c) (hd : v.D=c*sumAt f v)
    (hz : ∀ i, (f i).z ≠ 0) (hs : Summable (fun i => weight (block v (f i)).r))
    (hb : v.b=0) (hm : Slice f c v) (he : 0<v.inner) :
    n*v.inner < v.D := by
  have ho : Dilation.OrbitMin (ofPoint v).terms := by
    rw [agree v h.2.2.2.2.1]
    exact Dilation.pullback (orbital h hd hm)
  have w := winding h hd hm
  obtain ⟨hx,hy,hu,hv,hf,_,ht⟩ := h
  rw [← FluxBalance.recover v hf] at he ⊢
  exact EnergyLimit.reduced hn cert (valid hx hy hu hv hf ht) ho
    (by simp [State.terms,ofPoint,hb]) he
    (both _ (regular f v ht hz hs) hc hd (toState f v hf w))

end LeadingFields
