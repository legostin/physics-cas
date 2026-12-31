module

public import PhysicsCAS.Ceiling

/-! A triangular contraction of a tilted plane. At any chosen real ratio k,
one square controls all directions in the plane, uniformly in the winding. -/
@[expose] public section
noncomputable section
namespace PlaneContraction
open WindingTrial ScaleOrbit LeadingFields OddLattice Real Filter Topology
set_option maxHeartbeats 2000000

def first (t : ℝ) := (1-t)/(1+t)
def second (k t : ℝ) := first (k^2*t)
def offset (k t : ℝ) := 4*k*t/((1+t)*(1+k^2*t))

theorem square (k x y : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (x^2+y^2)-((first t*x+offset k t*y)^2+(second k t*y)^2) =
      4*t*((1+k^2*t)*x-k*(1-t)*y)^2/((1+t)^2*(1+k^2*t)^2) := by
  unfold second first offset
  field_simp
  ring

theorem derivs (k : ℝ) :
    HasDerivAt first (-2) 0 ∧ HasDerivAt (second k) (-2*k^2) 0 ∧
    HasDerivAt (offset k) (4*k) 0 := by
  have d := hasDerivAt_id' (0:ℝ)
  have e := d.const_mul (k^2)
  refine ⟨?_,?_,?_⟩
  · convert (d.const_sub 1).fun_div (d.const_add 1) (by norm_num) using 1
    · rfl
    norm_num
  · convert (e.const_sub 1).fun_div (e.const_add 1) (by norm_num) using 1
    · rfl
    norm_num
    ring
  · convert (d.const_mul (4*k)).fun_div
      ((d.const_add 1).fun_mul (e.const_add 1)) (by norm_num) using 1
    · rfl
    norm_num

def point (v : Point) (f g h d : ℝ) : Point :=
  {v with F:=f*v.F, W:=g*v.W, dw:=(f*v.dw+h)/g, D:=d}

def along (v : Point) (k t : ℝ) := point v (first t) (second k t) (offset k t) 0

theorem volEq (v : Point) (f g h d : ℝ) :
    (point v f g h d).volume = v.volume*(f*g) := by
  simp only [point,Point.volume]
  ring

theorem blockEq (v : Point) (m : Mode) (f g h : ℝ) (hg : 0<g) :
    let b := block v m
    (block (point v f g h 0) m).r = b.N + (f*b.A+h*b.B)^2+(g*b.B)^2 := by
  simp only [point,block,Block.r]
  field_simp
  ring

variable {v : Point}

theorem periods (hv : Periods v) (k t : ℝ) (hf : 0<first t) (hg : 0<second k t) :
    Periods (along v k t) := by
  obtain ⟨hx,hy,hu,hv,hf₀,hw,hz⟩ := hv
  exact ⟨hx,hy,hu,hv,mul_pos hf hf₀,mul_pos hg hw,hz⟩

theorem compareBlock (v : Point) (m : Mode) (k t : ℝ) (ht : 0 ≤ t) (hg : 0<second k t) :
    (block (along v k t) m).r ≤ (block v m).r := by
  unfold along
  rw [blockEq v m _ _ _ hg]
  have h := square k (block v m).A (block v m).B ht
  have e := sub_nonneg.mp (h.ge.trans' (by positivity))
  unfold Block.r
  linarith

theorem sumBound (hv : Periods v) (a k t : ℝ) (ht : 0 ≤ t)
    (hf : 0<first t) (hg : 0<second k t) :
    sumAt (grid a) v ≤ sumAt (grid a) (along v k t) := by
  have h := periods hv k t hf hg
  apply Summable.tsum_le_tsum _ (converges hv a) (converges h a)
  intro i
  have r := (regular (grid a) _ h.2.2.2.2.2.2
    (fun j => nz j.2.2.2.2) (converges h a)).1 i
  have x := WindingTrial.compare (u:=(block v (grid a i)).r) zero_lt_one
    (by simpa only [one_pow,one_mul,Function.comp_apply] using compareBlock v (grid a i) k t ht hg) r.2
  simpa only [one_pow,div_one,Function.comp_apply] using x

end PlaneContraction
