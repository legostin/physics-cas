module

public import ReturnSpec
public import OAI.MathematicalPhysics.NewtonianGravity.Five

/-! The uniformity in the six-body entropy theorem cannot be extended to any
preassigned approach to t=0 for *all* pure families with the prescribed initial law.
We use the finite-time propagation theorem from the same source revision. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
@[expose] public section
noncomputable section

namespace PhysicsCAS.December
open Set Filter MeasureTheory
open scoped Topology ENNReal

open OAI.MathematicalPhysics
open OAI.MathematicalPhysics.NewtonianGravity.Five
open OAI.MathematicalPhysics.NewtonianGravity.Five.Example

abbrev target := gravity.embedLaw launch
abbrev evolution := Hamilton.evolution gravity.system.pot

theorem solves {h : ℝ} (hh : 0<h) :
    NewtonianEntanglement.Schrodinger (NewtonianEntanglement.potential mass) h (evolution h) := by
  have H := NewtonianQuantum.labEvolution (by decide : 2≤6) (by decide : 2≤3) mass setup.pos hh
  exact ⟨H.zero,H.add,H.continuous,H.comm,H.equation⟩

theorem normal :
    let law := Measure.pi fun _ : Fin 6 => ProbabilityTheory.stdGaussian Particle
    target.toMeasure=(law.prod law).map (Prod.map transform transform) := by
  have v : gravity.speed=1 := gravity.speed_of_normalized rfl setup.total
  have e : ⇑gravity.embedPhase=Prod.map transform transform := by
    funext z
    rw [gravity.embedPhase_apply,v,one_smul]
    have point (x : Fin 6 → Particle) : gravity.frame.embed x=transform x := by
      refine PiLp.ext fun i => ?_
      exact NewtonianGravity.Frame.lab_embed_apply mass 3 setup.pos x i
    rw [point,point]
    rfl
  change launch.toMeasure.map gravity.embedPhase=_
  rw [e]
  rfl

theorem gaussianOfLimit {ψ : ℝ → State} {norm : ∀ h, ‖ψ h‖=1}
    (law : Tendsto (fun h => husimi h (Ensemble.pure (ψ h) (norm h))) (𝓝[>] 0) (𝓝 target)) :
    Gaussian ψ := by
  refine ⟨target,_,normal,?_,law⟩
  intro h hh
  exact (NewtonianQuantum.husimi_eq hh (Ensemble.pure _ (norm h))).symm

/-- A compactification limit supported entirely in the original phase space
is already a weak limit there (use the open-set criterion). -/
theorem backToPhase {ρ : ℝ → ProbabilityMeasure (Space × Space)}
    (k : Tendsto (fun h => K.push (ρ h)) (𝓝[>] 0) (𝓝 (K.push target))) :
    Tendsto ρ (𝓝[>] 0) (𝓝 target) := by
  apply tendsto_of_forall_isOpen_le_liminf'
  intro G openG
  have v := K.isOpenEmbedding_emb.isOpenMap G openG
  have same (μ : ProbabilityMeasure (Space × Space)) :
      (K.push μ).toMeasure (K.emb '' G) = μ.toMeasure G := by
    unfold K.push
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply K.continuous_emb.measurable
      v.measurableSet,preimage_image_eq _ K.isOpenEmbedding_emb.injective]
  have y := ProbabilityMeasure.le_liminf_measure_open_of_tendsto k v
  simpa only [same] using y

theorem retime {ψ : ℝ → State} {hn : ∀ h, ‖ψ h‖=1}
    (initial : Tendsto (fun h => husimi h (Ensemble.pure (ψ h) (hn h))) (𝓝[>] 0) (𝓝 target))
    {τ : ℝ → ℝ} (time : Tendsto τ (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun h => husimi h (Ensemble.pure (evolution h (τ h) (ψ h))
      (((evolution h (τ h)).norm_map _).trans (hn h)))) (𝓝[>] 0) (𝓝 target) := by
  let wave (h : ℝ) := Ensemble.pure (ψ h) (hn h)
  have setupLaw : gravity.Setup gravity.mass .lab launch wave :=
    ⟨gravity.reference_self setup.total, setup.dim, by rw [Example.lab]; rfl, trivial,
      experiment.density.ac,initial⟩
  have transport := newtonianThresholds.physicalFinite setupLaw
  have same : gravity.limitLaw launch 0 = K.push target := by
    apply ProbabilityMeasure.toMeasure_injective
    unfold Gravity.limitLaw System.classical K.push
    rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map]
    apply Measure.map_congr
    filter_upwards [transport.good] with z hz
    have h := hz 0
    rw [gravity.system.good_zero,←gravity.system.flow_source_zero] at h
    rw [gravity.system.F_of_mem h,gravity.system.vf.flow_zero]
  have moving := (transport.tendsto tendsto_id time).1
  rw [same] at moving
  apply backToPhase
  simpa only [System.joint,wave,System.evolve_pure,id_eq,evolution] using moving

theorem prescribedReturn : PrescribedReturn evolution := by
  obtain ⟨u,hu,initial,zero,_⟩ := Example.entanglement.product
  let φ := fun h => Entropy.tensor (u h)
  have hn : ∀ h, ‖φ h‖=1 := fun h => Entropy.norm_tensor _ (hu h)
  refine ⟨fun _ hh => solves hh,u,φ,hu,fun _ => Entropy.tensor_ae _,
    ⟨hn,gaussianOfLimit (norm:=hn) initial.launch⟩,
    (Example.gaussianPure φ hn initial.launch).1,zero,?_⟩
  intro τ time
  let ψ := fun h => evolution h (-τ h) (φ h)
  have normψ : ∀ h, ‖ψ h‖=1 := fun h => ((evolution h (-τ h)).norm_map _).trans (hn h)
  have law := retime (ψ:=φ) (hn:=hn) initial.launch
    (show Tendsto (fun h => -τ h) (𝓝[>] 0) (𝓝 0) by simpa using time.neg)
  refine ⟨ψ,⟨normψ,gaussianOfLimit (norm:=normψ) law⟩,(Example.gaussianPure ψ normψ law).1,?_⟩
  intro h hh
  have eq : evolution h (τ h) (ψ h) = φ h := by
    change evolution h (τ h) (evolution h (-τ h) (φ h))=_
    rw [←(solves hh).add,add_neg_cancel,(solves hh).zero]
  exact ⟨eq,fun S => eq.symm ▸ zero S h⟩

def offset (k : ℕ) := 1/(k+1 : ℝ)

theorem offset_pos (k : ℕ) : 0<offset k := by unfold offset; positivity

def tested (k : ℕ) (radius : ℝ) : Set ℝ :=
  insert 0 (Icc (-(k+1 : ℝ)) (k+1 : ℝ) \ Ioo (offset k-radius) (offset k+radius))

theorem testTime {φ : ℝ → State} (run : Diverges evolution φ)
    (k : ℕ) {d : ℝ} (hd : 0<d) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ t∈tested k d, ∀ S : Set (Fin 6),
      S.Nonempty → Sᶜ.Nonempty → ENNReal.ofReal (k+1 : ℝ) ≤
        NewtonianEntanglement.entanglement S (evolution h (t-offset k) (φ h)) := by
  have closed : IsCompact (tested k d) := (isCompact_Icc.diff isOpen_Ioo).insert 0
  have good : 0 ∉ (fun t => t-offset k) '' tested k d := by
    rintro ⟨t,ht,eq⟩
    have e : t=offset k := sub_eq_zero.mp eq
    subst t
    rcases mem_insert_iff.mp ht with bad | rest
    · exact (offset_pos k).ne' bad
    exact rest.2 (show offset k∈Ioo _ _ from ⟨sub_lt_self _ hd, lt_add_of_pos_right _ hd⟩)
  have pass := run _ (closed.image (continuous_id.sub continuous_const)) good (k+1)
  exact pass.mono fun h y t ht => y _ ⟨t,ht,rfl⟩

theorem benchmarks (b : ℕ → ℝ → ℝ) (hb : ∀ i, Tendsto (b i) (𝓝[>] 0) (𝓝 0))
    (k : ℕ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i≤k, b i h < offset k ∧ h^offset i < offset k := by
  apply (eventually_all_finite (Set.finite_Iic k)).mpr
  intro i _
  have hp : Tendsto (fun x : ℝ => x ^ offset i) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 (offset i) (.inr (offset_pos i).le)).tendsto
    rw [Real.zero_rpow (offset_pos i).ne'] at h
    exact h.mono_left nhdsWithin_le_nhds
  exact ((hb i).eventually_lt_const (offset_pos k)).and (hp.eventually_lt_const (offset_pos k))

theorem narrowReturn (result : PrescribedReturn evolution) : NarrowReturn evolution := by
  obtain ⟨_,_,φ,_,_,_,run,_,ret⟩ := result
  intro b hb d hd
  obtain ⟨R,grow,_,pass⟩ := GrowingTests.select
    (fun k => (benchmarks b hb k).and (testTime run k (hd k))) budgetExists
  let τ := fun h => offset (R h)
  have limit : Tendsto τ (𝓝[>] 0) (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat.comp grow
  obtain ⟨ψ,norm,high,zero⟩ := ret τ limit
  refine ⟨ψ,R,τ,norm,high,grow,fun _ => rfl,limit,?_,?_,fun h hh => (zero h hh).2,?_⟩
  · intro i
    filter_upwards [pass,tendsto_atTop.mp grow i] with h hpass hi
    exact ((hpass (R h) le_rfl).1 i hi).1
  · intro p hp
    obtain ⟨i,hi⟩ := exists_nat_one_div_lt hp
    have small : ∀ᶠ h in 𝓝[>] (0:ℝ), h<1 :=
      (tendsto_nhdsWithin_iff.mp tendsto_id).1.eventually_lt_const zero_lt_one
    filter_upwards [pass,tendsto_atTop.mp grow i,self_mem_nhdsWithin,small] with h hpass le hh low
    exact (Real.rpow_le_rpow_of_exponent_ge hh low.le hi.le).trans_lt
      (((hpass (R h) le_rfl).1 i le).2)
  filter_upwards [pass,self_mem_nhdsWithin] with h hpass hh
  intro t ht
  have mem : t∈tested (R h) (d (R h)) := by
    apply mem_insert_iff.mpr
    rcases ht with eq|⟨range,far⟩
    · exact .inl eq
    refine .inr ⟨abs_le.mp range,?_⟩
    rintro ⟨low,high'⟩
    apply far.not_gt
    change |t-offset (R h)|<_
    exact abs_lt.mpr ⟨by linarith only [low],by linarith only [high']⟩
  have same : evolution h (t-offset (R h)) (φ h)=evolution h t (ψ h) := by
    rw [←(zero h hh).1,←(solves hh).add]
    exact congrArg (fun s => evolution h s (ψ h)) (sub_add_cancel t (τ h))
  have ok := (hpass (R h) le_rfl).2 t mem
  rw [same] at ok
  exact ok

theorem entropyReturn : ∃ U : Evolution, PrescribedReturn U ∧ NarrowReturn U := by
  exact ⟨evolution,prescribedReturn,narrowReturn prescribedReturn⟩

end PhysicsCAS.December
