import PhysicsCAS.Copies
import Mathlib.Tactic.FinCases

noncomputable section
namespace Generated
open CopyBound CopyBound.Nearest CopyBound.Wave
open scoped Matrix
set_option maxHeartbeats 14000000
set_option maxRecDepth 10000

open CopyBound.Cubic
theorem constraints (x y u v w : ℂ) :
    Fits (datum x y u v w) ↔
    ((1:ℂ)*u*u*w + (-1:ℂ)*u*v*x + (-2:ℂ)*u*v*y + (-1:ℂ)*v*v*w)=0 ∧
    ((1:ℂ)*u*u*v + (-2:ℂ)*u*w*x + (-1:ℂ)*u*w*y + (-1:ℂ)*v*w*w)=0 ∧
    ((1:ℂ)*u*u*u + (1:ℂ)*u*v*v + (-2:ℂ)*u*w*w + (-2:ℂ)*u*x*x + (-5:ℂ)*u*x*y + (-2:ℂ)*u*y*y + (-3:ℂ)*v*w*x)=0 ∧
    ((1:ℂ)*u*u*u + (-2:ℂ)*u*v*v + (1:ℂ)*u*w*w + (-2:ℂ)*u*x*x + (-5:ℂ)*u*x*y + (-2:ℂ)*u*y*y + (-3:ℂ)*v*w*y)=0 ∧
    ((1:ℂ)*u*u*v + (-1:ℂ)*u*w*x + (-2:ℂ)*u*w*y + (-1:ℂ)*v*v*v + (-1:ℂ)*v*x*x + (-1:ℂ)*v*x*y + (2:ℂ)*v*y*y)=0 ∧
    ((1:ℂ)*u*u*w + (-2:ℂ)*u*v*x + (-1:ℂ)*u*v*y + (-1:ℂ)*w*w*w + (2:ℂ)*w*x*x + (-1:ℂ)*w*x*y + (-1:ℂ)*w*y*y)=0 ∧
    ((1:ℂ)*u*u*x + (-1:ℂ)*u*u*y + (-2:ℂ)*v*v*x + (-1:ℂ)*v*v*y + (1:ℂ)*w*w*x + (2:ℂ)*w*w*y + (-2:ℂ)*x*x*x + (-3:ℂ)*x*x*y + (3:ℂ)*x*y*y + (2:ℂ)*y*y*y)=0 := by
  have s : shaped (datum x y u v w) := ⟨x,y,u,v,w,rfl⟩
  rw [Cubic.criterion s]
  constructor
  · intro h
    have w0 := h 0 1 (by decide)
    have w1 := h 0 2 (by decide)
    have w2 := h 0 3 (by decide)
    have w3 := h 0 4 (by decide)
    have w4 := h 1 2 (by decide)
    have w5 := h 1 3 (by decide)
    have w6 := h 1 4 (by decide)
    norm_num [wedge,entry,coord,Deviator,I₂,Matrix.trace,Matrix.mul_apply,
      Fin.sum_univ_succ,datum] at w0 w1 w2 w3 w4 w5 w6
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · linear_combination (-1:ℂ)*w3 + (-2:ℂ)*w6
    · linear_combination (-2:ℂ)*w2 + (-1:ℂ)*w5
    · linear_combination (-3:ℂ)*w1
    · linear_combination (-3:ℂ)*w4
    · linear_combination (-1:ℂ)*w2 + (-2:ℂ)*w5
    · linear_combination (-2:ℂ)*w3 + (-1:ℂ)*w6
    · linear_combination (3:ℂ)*w0
  · rintro ⟨h0,h1,h2,h3,h4,h5,h6⟩ i j ij
    have w0 : wedge (datum x y u v w) 0 1=0 := by
      norm_num [wedge,entry,coord,Deviator,I₂,Matrix.trace,Matrix.mul_apply,
        Fin.sum_univ_succ,datum]
      linear_combination (1/3:ℂ)*h6
    have w1 : wedge (datum x y u v w) 0 2=0 := by
      norm_num [wedge,entry,coord,Deviator,I₂,Matrix.trace,Matrix.mul_apply,
        Fin.sum_univ_succ,datum]
      linear_combination (-1/3:ℂ)*h2
    have w2 : wedge (datum x y u v w) 0 3=0 := by
      norm_num [wedge,entry,coord,Deviator,I₂,Matrix.trace,Matrix.mul_apply,
        Fin.sum_univ_succ,datum]
      linear_combination (-2/3:ℂ)*h1 + (1/3:ℂ)*h4
    have w3 : wedge (datum x y u v w) 0 4=0 := by
      norm_num [wedge,entry,coord,Deviator,I₂,Matrix.trace,Matrix.mul_apply,
        Fin.sum_univ_succ,datum]
      linear_combination (1/3:ℂ)*h0 + (-2/3:ℂ)*h5
    have w4 : wedge (datum x y u v w) 1 2=0 := by
      norm_num [wedge,entry,coord,Deviator,I₂,Matrix.trace,Matrix.mul_apply,
        Fin.sum_univ_succ,datum]
      linear_combination (-1/3:ℂ)*h3
    have w5 : wedge (datum x y u v w) 1 3=0 := by
      norm_num [wedge,entry,coord,Deviator,I₂,Matrix.trace,Matrix.mul_apply,
        Fin.sum_univ_succ,datum]
      linear_combination (1/3:ℂ)*h1 + (-2/3:ℂ)*h4
    have w6 : wedge (datum x y u v w) 1 4=0 := by
      norm_num [wedge,entry,coord,Deviator,I₂,Matrix.trace,Matrix.mul_apply,
        Fin.sum_univ_succ,datum]
      linear_combination (-2/3:ℂ)*h0 + (1/3:ℂ)*h5
    have w7 : wedge (datum x y u v w) 2 3=0 := by
      norm_num [wedge,entry,coord,Deviator,I₂,Matrix.trace,Matrix.mul_apply,
        Fin.sum_univ_succ,datum]
      linear_combination (1:ℂ)*h0
    have w8 : wedge (datum x y u v w) 2 4=0 := by
      norm_num [wedge,entry,coord,Deviator,I₂,Matrix.trace,Matrix.mul_apply,
        Fin.sum_univ_succ,datum]
      linear_combination (1:ℂ)*h1
    have w9 : wedge (datum x y u v w) 3 4=0 := by
      norm_num [wedge,entry,coord,Deviator,I₂,Matrix.trace,Matrix.mul_apply,
        Fin.sum_univ_succ,datum]
      linear_combination (1/3:ℂ)*h2 + (-1/3:ℂ)*h3
    fin_cases i <;> fin_cases j
    · exact ((by decide : ¬ (0:Fin 5)<0) ij).elim
    · exact w0
    · exact w1
    · exact w2
    · exact w3
    · exact ((by decide : ¬ (1:Fin 5)<0) ij).elim
    · exact ((by decide : ¬ (1:Fin 5)<1) ij).elim
    · exact w4
    · exact w5
    · exact w6
    · exact ((by decide : ¬ (2:Fin 5)<0) ij).elim
    · exact ((by decide : ¬ (2:Fin 5)<1) ij).elim
    · exact ((by decide : ¬ (2:Fin 5)<2) ij).elim
    · exact w7
    · exact w8
    · exact ((by decide : ¬ (3:Fin 5)<0) ij).elim
    · exact ((by decide : ¬ (3:Fin 5)<1) ij).elim
    · exact ((by decide : ¬ (3:Fin 5)<2) ij).elim
    · exact ((by decide : ¬ (3:Fin 5)<3) ij).elim
    · exact w9
    · exact ((by decide : ¬ (4:Fin 5)<0) ij).elim
    · exact ((by decide : ¬ (4:Fin 5)<1) ij).elim
    · exact ((by decide : ¬ (4:Fin 5)<2) ij).elim
    · exact ((by decide : ¬ (4:Fin 5)<3) ij).elim
    · exact ((by decide : ¬ (4:Fin 5)<4) ij).elim

end Generated

#print axioms Generated.constraints
#print axioms CopyBound.test
#print axioms CopyBound.pivot
#print axioms CopyBound.no_pivot
#print axioms CopyBound.Cubic.criterion
#print axioms CopyBound.Wave.invisible
#print axioms CopyBound.Wave.single
#print axioms CopyBound.Wave.boost
#print axioms CopyBound.Nearest.exact_distance
#print axioms CopyBound.Nearest.criterion
#print axioms CopyBound.Nearest.peak_bounds
#print axioms CopyBound.Nearest.relative
#print axioms CopyBound.Nearest.peak_frame
#print axioms CopyBound.Nearest.equality
#print axioms CopyBound.sharp
#print axioms CopyBound.fields
#print axioms CopyBound.demands
