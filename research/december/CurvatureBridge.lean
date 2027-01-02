module

public import CurvatureSpec
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Programmed
public import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.EmitterCurvatureDefs
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.CalProgramFast
import OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching.Lor.LorSpaceBasic

/-! Use the winding conclusion proved in the full development. The scalar
limsup in the short public statement alone would be insufficient. -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
noncomputable section
namespace PhysicsCAS.December
open OAI.MathematicalPhysics.VacuumCollapse.SmoothBranching
open OAI.MathematicalPhysics.VacuumCollapse.CosmicCensorship
open Set Filter CurvatureProbe
open scoped Topology ContDiff

private theorem resolve {f : ℝ → ℂ} {a : ℝ} (h : Sweep f a) : Resolves f a := by
  intro w hw
  have q := trigger h w hw
  refine ⟨q,fun x L inject => ?_⟩
  obtain ⟨τ,r⟩ := record q x L
  exact ⟨τ,r,fun _ _ degree zero => r.separates inject degree zero⟩

variable {N : Mfd 4} {g : Lor N} {M : Set N} {a : ℝ}
  {b : Bool} {γ : ℝ → Tangent N}

private theorem plans {f : ℝ → ℂ} (h : Sweep f a) : Plans f a := by
  intro b hb
  have k : Sweep f (max a b) := by
    intro z u hu c d hc hd
    obtain ⟨t,ht,r,tall,angle⟩ := h z u hu (max b c) d (max_lt hb hc) hd
    exact ⟨t,⟨max_lt ht.1 (max_lt_iff.mp r).1,ht.2⟩,(max_lt_iff.mp r).2,tall,angle⟩
  refine ⟨resolve k,?_,fun E _ => PolynomialProbe.Robust.stableSampling k E⟩
  intro d hd ρ pos
  have path := PolynomialProbe.Robust.Relative.rays k
  exact ⟨PolynomialProbe.Robust.Relative.sharp path hd pos,
    fun _ h => PolynomialProbe.Robust.Relative.minimum hd pos h,
    PolynomialProbe.Robust.Relative.maximum path hd pos,
    PolynomialProbe.Robust.Relative.optimal path hd pos,
    fun le => PolynomialProbe.Robust.Relative.obstruction hd le f⟩

private theorem sample [KAPI] (smooth : g.Regular 2 M)
    (orbit : g.IsEmitter M true b a γ) : Sampled g M b := by
  obtain ⟨e,chart,inside,angles⟩ := orbit.winds rfl
  refine ⟨a,orbit.neg,γ,orbit.geo,fun t ht => ⟨orbit.mem t ht,orbit.causal t ht,
    orbit.ne t ht,orbit.norm t ht⟩,orbit.k_fast,e,chart.cdOn,chart.symm_cdOn,inside,plans ?_⟩
  intro z u unit last demand hlast hdemand
  obtain ⟨l,r,al,after,_,neg,large,all⟩ := angles z last hlast demand hdemand
  obtain ⟨t,here,angle⟩ := all u unit
  have ht : t∈Ioo a 0 := ⟨al.trans_le here.1,here.2.trans_lt neg⟩
  have intrinsic : pair g e (γ t).base = g.curvaturePair e (γ t).base := by
    refine Complex.ext ?_ rfl
    exact smooth.kretsch_chart (orbit.mem t ht) chart (inside ht)
  refine ⟨t,ht,after.trans_le here.1,?_⟩
  dsimp only
  rw [intrinsic]
  exact ⟨large t here,angle⟩

/-- Retain the original geometric conclusions on the same open set. The
geometric extraction follows the public CosmicCensorship proof in openai/math. -/
public theorem viaVisibility (full : ProgrammableVisibility) [KAPI] : CurvatureSampling := by
  obtain ⟨_,available,run⟩ := (full 100 le_rfl).exists_of
  obtain ⟨s,ok,fast,more⟩ := available.exists_script
  obtain ⟨_,_,first,family⟩ := run s ok fast more
  filter_upwards [eventually_ge_atTop first] with j hj
  obtain ⟨base,cert⟩ := family j hj
  obtain ⟨⟨_,_,mem,_⟩,_⟩ := cert.reference
  refine ⟨base.wide,cert.wide_open,⟨_,mem⟩,?_⟩
  intro data hdata
  let D := base.dev data
  obtain ⟨mg,hm,_,_,_,_,_,_,_,_,_,story⟩ := cert.outcome data hdata
  have facts := story.causal
  have sees (x) (hx : x∈D.M) := (facts.intrinsic x hx).mp (story.visible x hx)
  have reg : D.g.Regular 2 D.M := mg.toRegular.of_le (WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤))
  refine ⟨D.N,D.g,D.M,D.σ,mg,hm,story.complete,sees,?_,fun m => sample reg (facts.emitters m),?_⟩
  · intro ray light long W start cross par
    obtain ⟨_,_,_,_,_,_,bound,arrival⟩ := story.further.affine ray light long W start cross par
    exact ⟨bound,_,arrival⟩
  · have extension := facts.smooth
    have ne : (_ ∩ frontier D.M).Nonempty := extension.frontier_eq.symm ▸ extension.nonempty
    refine ⟨_,⟨extension.subset,?_⟩,extension.vacuum,extension.strong,extension.past,
      extension.depend_eq,extension.horizon_eq.trans extension.frontier_eq.symm,ne⟩
    obtain ⟨x,member,edge⟩ := ne
    intro sub
    exact edge.2 (mg.isOpen.interior_eq.symm ▸ sub member)

end PhysicsCAS.December
