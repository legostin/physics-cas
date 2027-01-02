module

public import PhysicsCAS.EdgePeak

/-! The signed residual is an affine function of edge rate after multiplication by n. Thus one integral per end suffices for the real threshold. -/
@[expose] public section
noncomputable section
namespace Beam
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 2300000

open Pulse
namespace Edge

variable {n e a : ℝ}

def rise (e a : ℝ) := 1/(1-a*e^2*mass)^2-1
def boundary (e a : ℝ) := 2+2*(prim (mean tilt e) 1-output ramp e a)/rise e a
def critical (e : ℝ) := boundary e (maxTune e)

theorem inside (he : 0<e) (hu : e≤1) (k : a ∈ Icc 0 (maxTune e)) (t : ℝ) :
    0<cover ramp e a t := by
  have v : ramp t∈Icc (0:ℝ) (3/4) := by rw [←trueMass]; exact rampRange t
  unfold cover
  linarith [(bounds he hu ⟨k.1,k.2.trans (maxRange e).2⟩ v).2]

theorem risePos (he : 0<e) (hu : e≤1) (k : a ∈ Ioc 0 (maxTune e)) : 0<rise e a := by
  have p := inside he hu (Ioc_subset_Icc_self k) 1
  rw [cover,rampFull (by norm_num : (3:ℝ)/4≤1)] at p
  have m : 0<mass := by rw [trueMass]; norm_num
  have l : 1-a*e^2*mass<1 := sub_lt_self _ (mul_pos (mul_pos k.1 (pow_pos he 2)) m)
  rw [rise,sub_pos,lt_div_iff₀ (pow_pos p 2),one_mul]
  exact pow_lt_one₀ p.le l (by decide)

theorem meanScale (h : 2≤n) (e : ℝ) :
    n*prim (mean (shape n) e) 1=2*prim (mean tilt e) 1+(n-2) := by
  have c : Continuous (mean tilt e) := by
    have := tiltSmooth.continuous
    unfold mean; fun_prop
  have s (x : ℝ) : mean (shape n) e x=mean tilt e (n*x)+mean tilt e (n*(1-x))-1 := by
    simp only [mean,shape]
    rcases ends h x with u|u
    · rw [tiltOff (.inr u),zero_sub,mul_neg,cosh_neg]
      simp
    simp [tiltOff (.inr u)]
  rw [edges c h (d:=1) (fun _ ht => by simp [mean,tiltOff (.inr ht)]) s,mul_one]

theorem fieldScale (h : 2≤n) (he : 0<e) (hu : e≤1) (k : a ∈ Icc 0 (maxTune e)) :
    n*output (shade n) e a=2*output ramp e a+(n-2)*(1+rise e a) := by
  have c : Continuous (lens ramp e a) :=
    continuous_const.div ((coverSmooth rampSmooth e a).continuous.pow 2)
      (fun t => pow_ne_zero _ (inside he hu k t).ne')
  let d := 1/(1-a*e^2*mass)^2
  have s (x : ℝ) : lens (shade n) e a x=lens ramp e a (n*x)+lens ramp e a (n*(1-x))-d := by
    simp only [lens,cover,shade,d]
    rcases ends h x with u|u
    · rw [rampFull (by linarith : 3/4≤n*x),add_sub_cancel_left,add_sub_cancel_left]
    rw [rampFull (by linarith : 3/4≤n*(1-x)),add_sub_cancel_right,add_sub_cancel_right]
  unfold output
  rw [edges c h (d:=d) (fun t ht => by rw [lens,cover,rampFull (by linarith : 3/4≤t)]) s]
  unfold d rise; ring

theorem equation (h : 2≤n) (he : 0<e) (hu : e≤1) (k : a ∈ Ioc 0 (maxTune e)) :
    n*(output (shade n) e a-prim (mean (shape n) e) 1)=(n-boundary e a)*rise e a := by
  have p := risePos he hu k
  rw [mul_sub,meanScale h,fieldScale h he hu (Ioc_subset_Icc_self k),boundary]
  field_simp
  ring

theorem sign (h : 2≤n) (he : 0<e) (hu : e≤1) :
    (prim (mean (shape n) e) 1≤output (shade n) e (maxTune e) ↔ critical e≤n) ∧
    (prim (mean (shape n) e) 1<output (shade n) e (maxTune e) ↔ critical e<n) := by
  have k : maxTune e ∈ Ioc 0 (maxTune e) := ⟨(maxRange e).1,le_rfl⟩
  have p : 0<n := by linarith
  have d := equation h he hu k
  have r := risePos he hu k
  unfold critical
  constructor
  · rw [←sub_nonneg,←sub_nonneg (b:=boundary e (maxTune e)) (a:=n),
      ←mul_nonneg_iff_of_pos_left p,d,mul_nonneg_iff_of_pos_right r]
  rw [←sub_pos,←sub_pos (b:=boundary e (maxTune e)) (a:=n),
    ←mul_pos_iff_of_pos_left p,d,mul_pos_iff_of_pos_right r]

end Edge
end Beam
