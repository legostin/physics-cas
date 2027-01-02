module

public import PhysicsCAS.GainMinimum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

set_option autoImplicit false
set_option maxHeartbeats 2800000
@[expose] public section
noncomputable section
namespace CopyBound.Gain
open Matrix Finset Nearest Half
open scoped ComplexConjugate

/-! Connect the two extreme fits while keeping power and the full
complex quadratic trace fixed. Use two arcs joined at t=0. -/

def block (x b c w : ℝ) : Tensor :=
  !![⟨x+b,c⟩,⟨0,w⟩,0; ⟨0,w⟩,⟨-x+b,c⟩,0; 0,0,⟨-2*b,-2*c⟩]

theorem block_values (x b c w : ℝ) :
    (block x b c w).IsSymm ∧ (block x b c w).trace=0 ∧
    power (block x b c w)=2*(x^2+3*b^2)+2*(w^2+3*c^2) ∧
    I₂ (block x b c w)=⟨2*(x^2+3*b^2)-2*(w^2+3*c^2),12*b*c⟩ := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [IsSymm]
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [block]
  · apply Complex.ext <;> simp [trace,block,Fin.sum_univ_succ] <;> ring
  · simp [power,block,Complex.sq_norm,Complex.normSq_apply,Fin.sum_univ_succ]
    ring
  apply Complex.ext <;> simp [block,I₂,trace,Fin.sum_univ_succ] <;> ring

def first (p l : ℝ) := Real.sqrt ((p-l)/12)
def last (l : ℝ) := Real.sqrt (l/24)
def realAxis (p l t : ℝ) := Real.sqrt ((p+l)/4-3*(max t 0)^2)
def cross (p l t : ℝ) := Real.sqrt ((p-l)/4-3*(max (-t) 0)^2)

def arc (d : ℂ) (p l t : ℝ) :=
  d • block (realAxis p l t) (max t 0) (max (-t) 0) (cross p l t)

variable {p l t : ℝ} {d m : ℂ}

theorem arc_cont (d : ℂ) (p l : ℝ) : Continuous fun t => loss (arc d p l t) := by
  have h (x y : ℝ) : (⟨x,y⟩:ℂ)=(x:ℂ)+y*Complex.I :=
    (Complex.re_add_im ⟨x,y⟩).symm
  apply cont
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [arc,block,realAxis,cross,h] <;> fun_prop

theorem parts (h : l≤p) (n : 0≤l) (e : t∈Set.Icc (-(first p l)) (last l)) :
    realAxis p l t ^ 2 + 3*(max t 0)^2=(p+l)/4 ∧
    cross p l t ^ 2 + 3*(max (-t) 0)^2=(p-l)/4 ∧ (max t 0)*(max (-t) 0)=0 := by
  have f : first p l ^ 2 = (p-l)/12 := Real.sq_sqrt (by linarith)
  have u : last l ^ 2 = l/24 := Real.sq_sqrt (by positivity)
  have a : max t 0 ≤ last l := max_le e.2 (Real.sqrt_nonneg _)
  have b : max (-t) 0 ≤ first p l :=
    max_le (neg_le.mp e.1) (Real.sqrt_nonneg _)
  refine ⟨?_,?_,?_⟩
  · rw [realAxis,Real.sq_sqrt]
    · ring
    nlinarith only [pow_le_pow_left₀ (le_max_right _ _) a 2,u,h,n]
  · rw [cross,Real.sq_sqrt]
    · ring
    nlinarith only [pow_le_pow_left₀ (le_max_right _ _) b 2,f]
  rcases le_total t 0 with v|v
  · rw [max_eq_right v,zero_mul]
  rw [max_eq_right (neg_nonpos.mpr v),mul_zero]

theorem arc_data (h : ‖m‖≤p) (j : ‖d‖=1) (k : d^2*‖m‖=m)
    (e : t∈Set.Icc (-(first p ‖m‖)) (last ‖m‖)) : Data (arc d p ‖m‖ t) p m := by
  obtain ⟨a,b,c⟩ := parts h (norm_nonneg _) e
  obtain ⟨s,z,u,v⟩ := block_values (realAxis p ‖m‖ t) (max t 0) (max (-t) 0) (cross p ‖m‖ t)
  unfold arc
  refine ⟨s.smul _,by rw [trace_smul,z,smul_zero],?_,?_⟩
  · rw [smul_power,j,u,a,b]
    ring
  rw [smul_second,v,a,b]
  refine Eq.trans ?_ k
  congr 1
  apply Complex.ext <;> simp only [Complex.ofReal_re,Complex.ofReal_im] <;> linarith only [c]


theorem left_end (h : ‖m‖≤p) (j : ‖d‖=1) (k : d^2*‖m‖=m) :
    loss (arc d p ‖m‖ (-(first p ‖m‖)))=p/2-‖m‖/4 := by
  have u := norm_nonneg m
  have f : first p ‖m‖ ^ 2 = (p-‖m‖)/12 := Real.sq_sqrt (by linarith)
  have n : 0≤first p ‖m‖ := Real.sqrt_nonneg _
  have b : cross p ‖m‖ (-(first p ‖m‖))=0 := by
    rw [cross,neg_neg,max_eq_left n,f,show (p-‖m‖)/4-3*((p-‖m‖)/12)=0 by ring,
      Real.sqrt_zero]
  have x : realAxis p ‖m‖ (-(first p ‖m‖))^2=(p+‖m‖)/4 := by
    rw [realAxis,max_eq_right (neg_nonpos.mpr n),Real.sq_sqrt] <;> nlinarith
  have a := (pair_optimal h j k x f).2
  rw [arc,neg_neg,max_eq_right (neg_nonpos.mpr n),max_eq_left n,b]
  have e (x y : ℝ) : block x 0 y 0 = pair x y := by
    ext i l : 1
    fin_cases i <;> fin_cases l <;> simp [block,pair] <;> rfl
  rw [e]
  exact (least _).unique a

theorem block_fits {x b w : ℝ} (u : 0≤x) (v : 0≤b) (n : 0≤w)
    (e : w^2=x^2-9*b^2) (d : ℂ) : Fits (d•block x b 0 w) := by
  have l : 3*b≤x := by nlinarith
  let A := Real.sqrt (x+3*b)
  let B := Real.sqrt (x-3*b)
  have a : A^2=x+3*b := Real.sq_sqrt (by linarith)
  have q : B^2=x-3*b := Real.sq_sqrt (by linarith)
  have r : A*B=w := by
    have f : (A*B)^2=w^2 := by rw [mul_pow,a,q,e];ring
    nlinarith [show 0≤A*B by positivity]
  let z : Vector3 := ![⟨A,0⟩,⟨0,B⟩,0]
  have f : block x b 0 w=copy 1 z := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [block,copy,line,shift,dot,z,Fin.sum_univ_succ,sq,Complex.div_re,Complex.div_im,
        Complex.normSq_apply] <;> linarith only [a,q,r]
  rw [f]
  have m : d•copy 1 z=copy d z := by
    rw [copy,copy,smul_sub,one_smul,smul_smul,shift,shift]
    congr 2
    ring
  rw [m]
  exact fits_copy d z

theorem right_end (h : l≤p) (n : 0≤l) (d : ℂ) :
    loss (arc d p l (last l))=0 := by
  have u : 0≤last l := Real.sqrt_nonneg _
  have q : last l ^ 2=l/24 := Real.sq_sqrt (by positivity)
  have f : last l ∈ Set.Icc (-(first p l)) (last l) :=
    ⟨(neg_nonpos.mpr (Real.sqrt_nonneg _)).trans u,le_rfl⟩
  obtain ⟨a,b,_⟩ := parts h n f
  rw [max_eq_left u] at a
  rw [max_eq_right (neg_nonpos.mpr u)] at b
  rw [arc,max_eq_left u,max_eq_right (neg_nonpos.mpr u)]
  exact loss_zero (block_fits (x:=realAxis p l (last l)) (w:=cross p l (last l))
    (Real.sqrt_nonneg _) u (Real.sqrt_nonneg _)
    (by linarith only [q,a,b]) d)


theorem connect (h : ‖m‖≤p) (a : 0≤l) (b : l≤p/2-‖m‖/4) :
    ∃ Q, Data Q p m ∧ IsLeast (Errors Q) l := by
  obtain ⟨d,j,k⟩ := direction_phase m
  have r : -(first p ‖m‖)≤last ‖m‖ :=
    (neg_nonpos.mpr (Real.sqrt_nonneg _)).trans (Real.sqrt_nonneg _)
  have z := intermediate_value_Icc' r (arc_cont d p ‖m‖).continuousOn
  obtain ⟨t,e,f⟩ := z (show l∈Set.Icc (loss (arc d p ‖m‖ (last ‖m‖)))
      (loss (arc d p ‖m‖ (-(first p ‖m‖)))) by
        rw [left_end h j k,right_end h (norm_nonneg _)]
        exact ⟨a,b⟩)
  refine ⟨_,arc_data h j k e,?_⟩
  rw [←f]
  exact least _


end CopyBound.Gain
