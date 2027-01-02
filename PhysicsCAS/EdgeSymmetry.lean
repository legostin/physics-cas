module

public import PhysicsCAS.EdgeMoment

/-! Recover exact normalized integrals from a single end profile. -/
@[expose] public section
noncomputable section
namespace Beam
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 2300000

open Pulse
namespace Edge

variable {f g : ℝ → ℝ} {n d : ℝ}

theorem cancel (h : ∀ x : ℝ, HasDerivAt f 0 x) (x : ℝ) : f x=f 0 := by
  have a := evalPrim (g:=fun _ => 0) continuous_const h x
  apply sub_eq_zero.mp
  rw [←a]
  simp [prim]

theorem massMirror (x : ℝ) : prim plateau x+prim plateau (1-x)=mass := by
  let A (s) := prim plateau s+prim plateau (1-s)
  have j (s : ℝ) : HasDerivAt A 0 s := by
    have h := primJet smoothPulse.smooth.continuous
    convert (h s).add ((h _).comp s ((hasDerivAt_id' _).const_sub 1)) using 1
    · rfl
    simp [reflect]
  rw [show prim plateau x+prim plateau (1-x)=A x from rfl,cancel j x]
  simp [A,mass,prim0]

theorem rampMirror (x : ℝ) : ramp x+ramp (1-x)=mass := by
  let A (s) := ramp s+ramp (1-s)
  have j (s : ℝ) : HasDerivAt A 0 s := by
    convert (rampJet s).add ((rampJet _).comp s ((hasDerivAt_id' _).const_sub 1)) using 1
    · rfl
    rw [show 4*(1-s)-1=1-(4*s-2) by ring,show 4*(1-s)-2=1-(4*s-1) by ring]
    linarith [massMirror (4*s-2),massMirror (4*s-1)]
  rw [show ramp x+ramp (1-x)=A x from rfl,cancel j x]
  simp [A,rampZero (by norm_num : (0:ℝ)≤1/4),rampFull (by norm_num : (3:ℝ)/4≤1)]

theorem rampArea : prim ramp 1=3/8 := by
  have c : Continuous (fun x => ramp (1-x)) := by have := rampSmooth.continuous; fun_prop
  have u : (∫ t in (0:ℝ)..1, ramp t+ramp (1-t)) = mass := by
    simp [rampMirror]
  rw [intervalIntegral.integral_add (rampSmooth.continuous.intervalIntegrable _ _)
    (c.intervalIntegrable _ _),intervalIntegral.integral_comp_sub_left ramp 1,
    sub_self,sub_zero,trueMass] at u
  unfold prim; linarith

theorem edges (h : Continuous f) (k : 2≤n) (z : ∀ t, 1≤t → f t=d)
    (q : ∀ x, g x=f (n*x)+f (n*(1-x))-d) :
    n*prim g 1=2*prim f 1+(n-2)*d := by
  have hn : n≠0 := by linarith
  have a : (∫ t in (1:ℝ)..n, f t)=(n-1)*d := by
    have r : (∫ t in (1:ℝ)..n, f t)=(∫ _ in (1:ℝ)..n, d) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le (show 1≤n by linarith)]
      exact fun t ht => z t ht.1
    rw [r,intervalIntegral.integral_const,smul_eq_mul]
  have l : Continuous (fun x => f (n*x)) := by fun_prop
  have r : Continuous (fun x => f (n*(1-x))) := by fun_prop
  have v : (∫ x in (0:ℝ)..1, f (n*(1-x))) = ∫ x in (0:ℝ)..1, f (n*x) := by
    simpa using intervalIntegral.integral_comp_sub_left (a:=0) (b:=1) (fun x => f (n*x)) 1
  have j : prim (fun x => f (n*x)) 1=n⁻¹*(prim f 1+(n-1)*d) := by
    rw [←a,←primAdd h]
    unfold prim
    rw [intervalIntegral.integral_comp_mul_left f hn,mul_zero,mul_one,smul_eq_mul]
  rw [show g=(fun x => f (n*x)+f (n*(1-x))-d) from funext q]
  unfold prim at j ⊢
  have both : Continuous (fun x => f (n*x)+f (n*(1-x))) := by fun_prop
  rw [intervalIntegral.integral_sub (both.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_add (l.intervalIntegrable _ _) (r.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,v,j]
  field_simp
  ring

theorem ends (k : 2≤n) (x : ℝ) : 1≤n*x ∨ 1≤n*(1-x) := by by_contra! h; linarith

theorem area (k : 2≤n) : n*prim (shade n) 1=(n-1)*(3/4) := by
  rw [edges rampSmooth.continuous k (d:=mass)
    (fun t ht => rampFull (by linarith)) (g:=shade n) (fun _ => rfl),rampArea,trueMass]
  ring

theorem second (k : 2≤n) : n*prim (fun s => shape n s^2) 1=2*prim (fun s => tilt s^2) 1 := by
  have t : Continuous (fun s => tilt s^2) := by have := tiltSmooth.continuous; fun_prop
  have q (x : ℝ) : shape n x^2=tilt (n*x)^2+tilt (n*(1-x))^2-0 := by
    unfold shape
    rcases ends k x with h|h <;> rw [tiltOff (.inr h)] <;> ring
  rw [edges t k (d:=0) (fun _ ht => by simp [tiltOff (.inr ht)]) q]
  ring

end Edge
end Beam
