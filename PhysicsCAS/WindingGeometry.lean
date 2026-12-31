module

public import PhysicsCAS.WindingPressure

/-! Realise the comparison as two paths of the original periods and w.
The first fibre coordinate of a mode already includes the fixed tilt. -/
@[expose] public section
noncomputable section
namespace WindingTrial
open GaugeCeiling ScaleOrbit FluxBalance Filter Topology
set_option maxHeartbeats 1600000

structure Mode where
  u : ℝ
  v : ℝ
  a : ℝ
  b : ℝ
  z : ℝ

def block (v : Point) (m : Mode) : Block :=
  ⟨(v.U*m.u)^2+(v.V*m.v)^2+(v.Z*m.z)^2,v.F*m.a+v.dw*v.W*m.b,v.W*m.b⟩

def move (v : Point) (σ t d : ℝ) : Point :=
  ⟨v.X*t^2,v.Y*t^2,v.U*t^2,v.V*t^2,v.F/t,v.W/t,v.Z*t^2,
   v.dx,v.dy,v.dw+shift σ t,v.b,v.n,v.m,v.G,d⟩

theorem commute (v : Point) (σ d : ℝ) {t : ℝ} (ht : 0<t) :
    ofPoint (move v σ t d) = lift (ofPoint v) σ t d := by
  simp only [move,lift,ofPoint,Point.data,State.mk.injEq,bend,magnetic,true_and,and_true]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,← inv_pow]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> field_simp

theorem volume (v : Point) (σ t d : ℝ) (ht : 0<t) :
    (move v σ t d).volume = v.volume*t^8 := by
  unfold Point.volume move
  field_simp

theorem moved (v : Point) (σ t d : ℝ) (ht : 0<t) (m : Mode) :
    (block (move v σ t d) m).r = (block v m).trial σ t := by
  simp only [block,move,Block.trial,Block.r]
  field_simp
  ring

variable {ι : Type*} (f : ι → Mode) (v : Point)

def sumAt := total (block v ∘ f)

def localTest (c : ℝ) :=
  ∀ σ : ℝ, σ=1 ∨ σ= -1 → ∀ᶠ t in 𝓝[>] (1:ℝ),
    v.inner ≤ (move v σ t (c*sumAt f (move v σ t 0))).inner/t^8

theorem toState (hf : 0<v.F) {c : ℝ} (hm : localTest f v c) :
    Trapped (ofPoint v) (block v ∘ f) c := by
  intro σ hs
  filter_upwards [hm σ hs,self_mem_nhdsWithin] with t ht hu
  have hp : 0<t := zero_lt_one.trans hu
  have e : sumAt f (move v σ t 0) = after (block v ∘ f) σ t := by
    simp only [sumAt,total,after,Function.comp_apply,moved v σ t 0 hp]
  rw [e,← FluxBalance.recover _ hf,← FluxBalance.recover _ (div_pos hf hp),
    commute v σ _ hp] at ht
  exact ht

theorem regular (hz : 0<v.Z) (hn : ∀ i, (f i).z ≠ 0)
    (h : Summable (fun i => weight (block v (f i)).r)) :
    Regular (block v ∘ f) := by
  refine ⟨?_,h⟩
  intro i
  have a := sq_pos_of_ne_zero (mul_ne_zero hz.ne' (hn i))
  simp only [Function.comp_apply,block,Block.r]
  constructor <;> positivity

end WindingTrial
