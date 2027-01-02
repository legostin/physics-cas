module

public import PhysicsCAS.EdgeInteger

/-! Two-sided inverse bounds and a uniform error on the large-rate law for a tuned profile. -/
@[expose] public section
noncomputable section
namespace Beam
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 2300000

open Pulse
namespace Edge

variable {n e a : ℝ}

def low : ℝ := 1454911/23040000
def high : ℝ := 3211/27648

theorem inverse (h : 2≤n) (he : 0<e) (hu : e≤1) (m : Match n e a) :
    a*(n-1) ∈ Icc low high := by
  obtain ⟨l,r⟩ := measured h he hu ⟨(negativeImpossible h he hu m).le,ceiling h he m⟩
  have y := m.equal
  unfold output at y
  rw [y] at l r
  constructor
  · apply le_of_mul_le_mul_left _ (pow_pos he 2)
    rw [low]
    linarith only [r,(excess h he hu).1]
  apply le_of_mul_le_mul_left _ (pow_pos he 2)
  rw [high]
  linarith only [l,(excess h he hu).2]

theorem location (h : 2≤n) (he : 0<e) (hu : e≤1) (m : Match n e a) :
    a ∈ Icc (low/(n-1)) (high/(n-1)) := by
  have p : 0<n-1 := by linarith
  rw [mem_Icc,div_le_iff₀ p,le_div_iff₀ p]
  exact inverse h he hu m

def coefficient (e : ℝ) := (4/3)*(prim (mean tilt e) 1-1)/e^2

theorem remainder {x : ℝ} (k : x ∈ Icc (0:ℝ) (3/64)) :
    1/(1-x)^2 ≤ 1+2*x+4*x^2 := by
  have p : 0<1-x := by linarith [k.2]
  rw [div_le_iff₀ (pow_pos p 2)]
  have r : 0≤1-6*x+4*x^2 := by linarith [sq_nonneg x,k.2]
  linarith only [mul_nonneg (sq_nonneg x) r]

theorem extra (h : 2≤n) (he : 0<e) (hu : e≤1) (p : a ∈ Icc 0 (maxTune e)) :
    output (shade n) e a≤1+(2*a*e^2+3*a^2*e^4)*prim (shade n) 1 := by
  let c := 2*a*e^2+3*a^2*e^4
  have b := (shadeSmooth n).continuous
  have l := (separatedGate h).lensCont (positiveCover h he hu p)
  have r : Continuous (fun t => 1+c*shade n t) := by fun_prop
  have eq : prim (fun t => 1+c*shade n t) 1=1+c*prim (shade n) 1 := by
    have k : Continuous (fun t => c*shade n t) := by fun_prop
    unfold prim
    rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _)
      (k.intervalIntegrable _ _),intervalIntegral.integral_const_mul]
    simp
  change _ ≤ 1+c*_
  rw [←eq]
  apply intervalIntegral.integral_mono_on zero_le_one (l.intervalIntegrable _ _)
    (r.intervalIntegrable _ _)
  intro t _
  let y := shade n t
  have q : y ∈ Icc (0:ℝ) (3/4) := shadeRange h t
  have f := remainder (bounds he hu ⟨p.1,p.2.trans (maxRange e).2⟩ q)
  change 1/(1-a*e^2*y)^2≤1+c*y
  unfold c
  linarith only [f,mul_nonneg (mul_nonneg (sq_nonneg a) (pow_nonneg he.le 4))
    (mul_nonneg q.1 (show 0≤3/4-y by linarith [q.2]))]

theorem rateLaw (h : 2≤n) (he : 0<e) (hu : e≤1) (m : Match n e a) :
    coefficient e - a*(n-1) ∈ Icc 0 ((3/2)*high^2*e^2/(n-1)) := by
  have p := negativeImpossible h he hu m
  have u := measured h he hu ⟨p.le,ceiling h he m⟩
  have v := extra h he hu ⟨p.le,realCap h he m⟩
  have t : n*(prim (lens (shade n) e a) 1-1)=2*(prim (mean tilt e) 1-1) := by
    rw [mul_sub,←output,m.equal,meanScale h]; ring
  have r : (3/2)*coefficient e*e^2=2*(prim (mean tilt e) 1-1) := by
    unfold coefficient; field_simp; ring
  have hn : 0<n-1 := by linarith
  constructor
  · apply le_of_mul_le_mul_left _ (pow_pos he 2)
    linarith only [u.1,t,r]
  have j := congrArg (fun s : ℝ => (2*a*e^2+3*a^2*e^4)*s) (area h)
  unfold output at v
  have z : (3/2)*coefficient e*e^2 ≤ (2*a*e^2+3*a^2*e^4)*(n-1)*(3/4) := by
    linarith only [r,t,j,mul_le_mul_of_nonneg_left v (show 0≤n by linarith)]
  have w := pow_le_pow_left₀ (mul_nonneg p.le hn.le) (inverse h he hu m).2 2
  rw [le_div_iff₀ hn]
  apply le_of_mul_le_mul_left _ (pow_pos he 2)
  linarith only [mul_le_mul_of_nonneg_right z hn.le,mul_le_mul_of_nonneg_right w (pow_nonneg he.le 4)]

end Edge
end Beam
