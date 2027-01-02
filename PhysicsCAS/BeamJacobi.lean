module

public import PhysicsCAS.BeamSource

/-! Three positive scalar Jacobi solutions in optical time with common endpoint jets and the same inverse-square moment. -/
@[expose] public section
noncomputable section
namespace Beam
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 2300000

open Pulse (Within)

variable {n e d a : ℝ} {f g : ℝ → ℝ}

def guide (f : ℝ → ℝ) (e t : ℝ) := exp (e*f t)
def length (r : ℝ → ℝ) := prim (fun s => 1/r s^2)

structure Channel (w p r : ℝ → ℝ) (m : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ r
  positive : ∀ t, 0<r t
  flat : ∀ t, t≤0 ∨ 1≤t → r t=1 ∧ deriv r t=0
  jacobi : ∀ t, HasDerivAt (deriv r) ((w t-p t)*r t) t
  agree : length r 1=m

theorem guideJet (h : ContDiff ℝ ∞ f) (e t : ℝ) :
    HasDerivAt (guide f e) (guide f e t*(e*deriv f t)) t :=
  (((diff h) t).hasDerivAt.const_mul e).exp

theorem vacuum (h : Gate n f g) (e : ℝ) :
    Channel (weight f e) (fun t => -strain f e t) (guide f e) (prim (mean f e) 1) := by
  refine ⟨(contDiff_const.mul h.fs).exp,fun t => exp_pos _,?_,?_,?_⟩
  · intro t ht
    rw [(guideJet h.fs e t).deriv]
    simp [guide,h.localized.1 t ht,outside h.localized.1 h.fs t ht]
  · intro t
    rw [show deriv (guide f e)=(fun t => guide f e t*(e*deriv f t)) from
      funext fun t => (guideJet h.fs e t).deriv]
    convert (guideJet h.fs e t).mul (((diff (next h.fs)) t).hasDerivAt.const_mul e) using 1
    unfold strain weight
    ring
  · have j : (fun s => 1/guide f e s^2)=(fun s => exp (-(2*e*f s))) := by
      funext s
      rw [guide,exp_neg,show 2*e*f s=e*f s+e*f s by ring,exp_add,sq,one_div]
    rw [length,j]
    exact (mirrorIntegral h e).2

theorem reverseVacuum (h : Gate n f g) (e : ℝ) :
    Channel (weight f e) (strain f e) (guide f (-e)) (prim (mean f e) 1) := by
  have a := vacuum h (-e)
  have p : (fun t => -strain f (-e) t)=strain f e := by funext t; simp [strain]
  have w : weight f (-e)=weight f e := by funext t; simp [weight]
  have m : mean f (-e)=mean f e := by funext t; simp [mean]
  rwa [p,w,m] at a

theorem coverJet (h : ContDiff ℝ ∞ g) (e a t : ℝ) :
    HasDerivAt (cover g e a) (-(a*e^2*deriv g t)) t :=
  (((diff h) t).hasDerivAt.const_mul (a*e^2)).const_sub 1

theorem Regular.matter (b : Regular n e a g) (h : Gate n f g) (v : output g e a=prim (mean f e) 1) :
    Channel (weight f e) (fun t => source f g n e a t ^ 2)
      (cover g e a) (prim (mean f e) 1) := by
  refine ⟨coverSmooth h.gs _ _,b.positive,?_,?_,v⟩
  · intro t ht
    rw [(coverJet h.gs e a t).deriv]
    simp [cover,h.localized.2 t ht,outside h.localized.2 h.gs t ht]
  · intro t
    rw [show deriv (cover g e a)=(fun t => -(a*e^2*deriv g t)) from
      funext fun t => (coverJet h.gs e a t).deriv,b.balance h]
    exact (((diff (next h.gs)) t).hasDerivAt.const_mul (a*e^2)).neg

theorem strainLive (h : Gate n f g) (he : 0<e) : ∃ s, strain f e s≠0 := by
  by_contra! t
  have z : ∀ s, deriv (deriv f) s=0 :=
    fun s => (mul_eq_zero.mp (t s)).resolve_left he.ne'
  have w := is_const_of_deriv_eq_zero (diff (next h.fs)) z (1/2/n) 0
  rw [h.peak,outside h.localized.1 h.fs 0 (.inl le_rfl)] at w
  linarith [h.wide]

structure Triple (w k E : ℝ → ℝ) (m : ℝ) : Prop where
  ks : ContDiff ℝ ∞ k
  es : ContDiff ℝ ∞ E
  localized : Within k ∧ Within E
  gravity : ∃ s, k s≠0
  light : ∃ s, E s≠0
  first : ∃ r, Channel w (fun t => -k t) r m
  second : ∃ r, Channel w k r m
  isotropic : ∃ r, Channel w (fun t => E t^2) r m

theorem matter (b : Budget n e d) (h : Gate n f g)
    (k : a ∈ Icc 0 d) (v : output g e a=prim (mean f e) 1) :
    Channel (weight f e) (fun t => source f g n e a t ^ 2)
      (cover g e a) (prim (mean f e) 1) :=
  (b.regular h k).matter h v

theorem Regular.triple (b : Regular n e a g) (h : Gate n f g) (v : output g e a=prim (mean f e) 1) :
    Triple (weight f e) (strain f e) (source f g n e a) (prim (mean f e) 1) :=
  ⟨strainSmooth h.fs e,b.sourceSmooth h,⟨strainOff h _,sourceOff h _ _⟩,
    strainLive h b.size,⟨_,b.sourceLive h⟩,⟨_,vacuum h e⟩,⟨_,reverseVacuum h e⟩,
    ⟨_,b.matter h v⟩⟩

theorem triple (b : Budget n e d) (h : Gate n f g)
    (k : a ∈ Icc 0 d) (v : output g e a=prim (mean f e) 1) :
    Triple (weight f e) (strain f e) (source f g n e a) (prim (mean f e) 1) :=
  (b.regular h k).triple h v

end Beam
