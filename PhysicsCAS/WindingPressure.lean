module

public import PhysicsCAS.WindingTrial

/-! One-sided pressure on w. The upper comparison is a finite expression,
so the derivative test does not require a differentiated lattice sum. -/
@[expose] public section
noncomputable section
namespace WindingTrial
open ScaleOrbit FluxBalance Real Filter Topology
set_option maxHeartbeats 2300000

def shear (s : State) := s.l^2*s.w/4-s.l*s.x*s.p/4+s.l*s.y*s.q/4
def bendCost (s : State) := s.l^2*(1+s.x^2+s.y^2)/4

def lift (s : State) (σ t d : ℝ) : State :=
  ⟨s.a/t^5,s.l/t^5,s.w+shift σ t,s.H/t^10,s.k/t^5,s.u/t^5,s.v/t^5,
   s.G,s.x,s.y,s.b,d⟩

def upper (s : State) (σ t : ℝ) :=
  t^12*(s.E+s.D+2*shear s*shift σ t+bendCost s*shift σ t^2)-s.D-s.E*t^30

theorem majorant (s : State) {σ t d : ℝ} (ht : 0<t) (hd : s.D/t^22 ≤ d)
    (hm : s.E ≤ (lift s σ t d).E/t^8) : 0 ≤ upper s σ t := by
  have e : t^10*((lift s σ t d).E + d) =
      s.E+s.D+2*shear s*shift σ t+bendCost s*shift σ t^2 := by
    simp only [lift,State.E,State.terms,Terms.energy,Terms.orbit,shear,bendCost,
      State.p,State.q,State.T]
    field_simp
    ring
  have a := (div_le_iff₀ (pow_pos ht _)).mp hd
  have b := (le_div_iff₀ (pow_pos ht _)).mp hm
  unfold upper
  rw [←e]
  linear_combination a + t^22*b

theorem slopeUpper (s : State) (σ : ℝ) :
    HasDerivAt (upper s σ) (12*s.D-18*s.E+12*shear s*σ) 1 := by
  have u := hasDerivAt_id' (1:ℝ)
  have d : HasDerivAt (shift σ) (6*σ) 1 := by
    have a := ((u.fun_pow 3).fun_sub
      ((hasDerivAt_const (1:ℝ) (1:ℝ)).fun_div (u.fun_pow 3) (by norm_num))).const_mul σ
    convert a using 1
    · rfl
    norm_num
    ring
  have h := ((((u.fun_pow 12).fun_mul (((d.const_mul (2*shear s)).const_add
    (s.E+s.D)).fun_add ((d.fun_pow 2).const_mul (bendCost s)))).sub_const
      s.D).fun_sub ((u.fun_pow 30).const_mul s.E))
  convert h using 1
  · rfl
  norm_num [shift]
  ring

theorem pressure (s : State) {σ : ℝ} (hm : ∀ᶠ t in 𝓝[>] (1:ℝ), 0 ≤ upper s σ t) :
    0 ≤ 12*s.D-18*s.E+12*shear s*σ := by
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp (slopeUpper s σ)).2
  have e : upper s σ 1=0 := by unfold upper shift; ring
  filter_upwards [hm,self_mem_nhdsWithin] with t ht hu
  rw [slope_def_field,e,sub_zero]
  exact div_nonneg ht (sub_nonneg.mpr (le_of_lt hu))

variable {ι : Type*} {s : State}

def Trapped (s : State) (f : ι → Block) (c : ℝ) :=
  ∀ σ : ℝ, σ=1 ∨ σ= -1 → ∀ᶠ t in 𝓝[>] (1:ℝ),
    s.E ≤ (lift s σ t (c*after f σ t)).E/t^8

theorem both (f : ι → Block) (h : Regular f) {c : ℝ} (hc : 0 ≤ c)
    (hd : s.D=c*total f) (hm : Trapped s f c) : |shear s| ≤ s.D-3*s.E/2 := by
  have test (σ : ℝ) (hs : σ=1 ∨ σ= -1) : 0 ≤ 12*s.D-18*s.E+12*shear s*σ := by
    apply pressure
    filter_upwards [hm σ hs,self_mem_nhdsWithin] with t ht hu
    have hp : 1 < t := hu
    refine majorant s (zero_lt_one.trans hp) ?_ ht
    rw [hd,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (comparison f h hs hp.le).2.1 hc
  exact abs_le.mpr ⟨by linarith [test 1 (.inl rfl)],by linarith [test (-1) (.inr rfl)]⟩

def allowance (z : Terms) := z.D-3*z.energy/2+(z.P+z.Q)/2

theorem bound (hs : |shear s| ≤ s.D-3*s.E/2) :
    |s.terms.l^2/4*s.terms.w| ≤ allowance s.terms := by
  obtain ⟨a,b⟩ := abs_le.mp hs
  have i := sq_nonneg (s.l*s.x-s.p)
  have j := sq_nonneg (s.l*s.x+s.p)
  have k := sq_nonneg (s.l*s.y-s.q)
  have l := sq_nonneg (s.l*s.y+s.q)
  simp only [allowance,shear,State.E,State.terms] at a b ⊢
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end WindingTrial
