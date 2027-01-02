module

public import PhysicsCAS.CopyPivot
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! Division-free membership. The exterior product of the two trace-free
parts vanishes, with no exception for zero invariants or a defective matrix. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
@[expose] public section
noncomputable section
namespace CopyBound.Cubic
open Matrix

def datum (x y u v w : ℂ) : Tensor :=
  !![x,u,v; u,y,w; v,w,-x-y]

def Deviator (Q : Tensor) : Tensor := Q*Q - (I₂ Q/3) • (1 : Tensor)
def Passes (Q : Tensor) := ∀ i j k l,
  Q i j * Deviator Q k l = Q k l * Deviator Q i j

def shaped (Q : Tensor) :=
  ∃ (x y u v w : ℂ), Q=datum x y u v w

def residual (Q : Tensor) (r : ℂ) :=
  Q*Q - r • Q + (r^2-I₂ Q/2) • (1 : Tensor)

variable {Q : Tensor} {r : ℂ}

theorem shape (sym : ∀ i j, Q i j=Q j i) (tr : Q.trace=0) : shaped Q := by
  refine ⟨Q 0 0,Q 1 1,Q 0 1,Q 0 2,Q 1 2,?_⟩
  simp [Matrix.trace,Fin.sum_univ_succ] at tr
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [datum]
  · exact sym _ _
  · exact sym _ _
  · exact sym _ _
  linear_combination tr

theorem third_power (s : shaped Q) :
    Q*Q*Q = (I₂ Q/2) • Q + (I₃ Q/3) • (1 : Tensor) := by
  obtain ⟨x,y,u,v,w,rfl⟩ := s
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [I₂,I₃,trace,Matrix.mul_apply,datum,Fin.sum_univ_succ] <;> ring

theorem shaped_trace (s : shaped Q) : Q.trace=0 := by
  obtain ⟨x,y,u,v,w,rfl⟩ := s
  simp [datum,trace,Fin.sum_univ_succ]

theorem third_eq (s : shaped Q) (e : Deviator Q=r•Q) : I₃ Q = r*I₂ Q := by
  have eq : Q*Q=r•Q+(I₂ Q/3)•(1:Tensor) := sub_eq_iff_eq_add.mp e
  rw [I₃,eq,add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul,trace_add,
    trace_smul,trace_smul,shaped_trace s,smul_zero,add_zero,I₂,smul_eq_mul]

theorem scalar_eq (s : shaped Q) (e : Deviator Q=r•Q) {i j : Fin 3} (h : Q i j≠0) :
    I₂ Q=6*r^2 := by
  have eq : Q*Q=r•Q+(I₂ Q/3)•(1:Tensor) := sub_eq_iff_eq_add.mp e
  have a := third_power s
  rw [eq,add_mul,Matrix.smul_mul,Matrix.smul_mul,Matrix.one_mul,eq,third_eq s e] at a
  have k := congrArg (fun M : Tensor => M i j) a
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] at k
  apply mul_right_cancel₀ h
  linear_combination -6*k

/-- Each required minor is an entry of the adjugate, possibly with reversed sign. -/
theorem adj (s : shaped Q) (i j k : Fin 3) (r : ℂ) :
    let R := Q + r • (1 : Tensor)
    R i j * R k k - R i k * R j k =
    if i=k ∨ j=k then 0 else if i=j then residual Q r (-i-k) (-i-k)
      else -residual Q r i j := by
  obtain ⟨x,y,u,v,w,rfl⟩ := s
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [residual,I₂,trace,Matrix.mul_apply,datum,Fin.sum_univ_succ,
      Fin.neg_def,Fin.sub_def] <;> ring

theorem necessary (h : Fits Q) : Passes Q := by
  obtain ⟨a,z,_,rfl⟩ := h
  have e : Deviator (copy a z) = shift a z • copy a z := by
    rw [Deviator,recurrence,second,show 6*shift a z^2/3=2*shift a z^2 by ring]
    exact add_sub_cancel_right _ _
  intro i j k l
  rw [e]
  simp only [Matrix.smul_apply,smul_eq_mul]
  ring

theorem sufficient (s : shaped Q) (h : Passes Q) : Fits Q := by
  rw [test]
  refine ⟨shaped_trace s,?_⟩
  by_cases nz : ∃ i j, Q i j ≠ 0
  · obtain ⟨i,j,ne⟩ := nz
    let t := Deviator Q i j / Q i j
    have e : Deviator Q=t•Q := by
      ext k l : 1
      rw [Matrix.smul_apply,smul_eq_mul,show t=Deviator Q i j/Q i j from rfl,
        div_mul_eq_mul_div,eq_div_iff ne,mul_comm (Deviator Q k l),h i j k l,mul_comm]
    have sq := scalar_eq s e ne
    have got : root Q = t := by
      rw [root,third_eq s e,sq]
      by_cases z : t=0
      · simp [z]
      field_simp
    have zero : residual Q t=0 := by
      rw [residual,sub_eq_iff_eq_add.mp e,add_sub_cancel_left,sq,←add_smul,
        show 6*t^2/3+(t^2-6*t^2/2)=0 by ring,zero_smul]
    intro i j k
    rw [lifted,got,←sub_eq_zero]
    simpa only [zero,Matrix.zero_apply,neg_zero,ite_self] using adj s i j k t
  push Not at nz
  have zero : Q=0 := by ext i j : 1; exact nz i j
  rw [zero]
  simp [lifted,root,I₂,I₃]

theorem iff_fit (s : shaped Q) : Passes Q ↔ Fits Q :=
  ⟨sufficient s,necessary⟩

/-- Five entries coordinatize a symmetric trace-free 3 by 3 matrix. -/
def coord : Fin 5 → Fin 3 × Fin 3 := ![(0,0),(1,1),(0,1),(0,2),(1,2)]

def entry (Q : Tensor) (i : Fin 5) := Q (coord i).1 (coord i).2

def wedge (Q : Tensor) (i j : Fin 5) :=
  entry Q i * entry (Deviator Q) j - entry Q j * entry (Deviator Q) i

theorem restore (s : shaped Q) :
    Q=datum (entry Q 0) (entry Q 1) (entry Q 2) (entry Q 3) (entry Q 4) := by
  obtain ⟨x,y,u,v,w,rfl⟩ := s
  rfl

theorem deviator_shape (s : shaped Q) : shaped (Deviator Q) := by
  apply shape
  · obtain ⟨x,y,u,v,w,rfl⟩ := s
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [Deviator,datum] <;> ring
  · simp [Deviator,I₂]

theorem smul_shape (s : shaped Q) (x : ℂ) : shaped (x•Q) := by
  obtain ⟨a,b,c,d,e,rfl⟩ := s
  refine ⟨x*a,x*b,x*c,x*d,x*e,?_⟩
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [datum]
  ring

theorem unique {R : Tensor} (s : shaped Q) (v : shaped R)
    (h : ∀ i, entry Q i = entry R i) : Q=R := by
  exact (restore s).trans ((by rw [h,h,h,h,h]) : datum (entry Q 0) (entry Q 1)
    (entry Q 2) (entry Q 3) (entry Q 4) = datum (entry R 0) (entry R 1)
    (entry R 2) (entry R 3) (entry R 4)) |>.trans (restore v).symm

theorem criterion (s : shaped Q) :
    Fits Q ↔ ∀ i j : Fin 5, i<j → wedge Q i j=0 := by
  constructor
  · intro f i j _
    exact sub_eq_zero.mpr (necessary f (coord i).1 (coord i).2 (coord j).1 (coord j).2)
  intro h
  have all (i j) : entry Q i * entry (Deviator Q) j = entry Q j * entry (Deviator Q) i := by
    rcases lt_trichotomy i j with a|a|a
    · exact sub_eq_zero.mp (h i j a)
    · rw [a]
    · exact (sub_eq_zero.mp (h j i a)).symm
  apply sufficient s
  by_cases nz : ∃ k, entry Q k≠0
  · obtain ⟨k,p⟩ := nz
    let t := entry (Deviator Q) k / entry Q k
    have e : Deviator Q = t•Q := by
      apply unique (deviator_shape s) (smul_shape s t)
      intro i
      change _ = t * entry Q i
      rw [show t=entry (Deviator Q) k / entry Q k from rfl, div_mul_eq_mul_div,
          eq_div_iff p,mul_comm (entry (Deviator Q) i),all k i,mul_comm]
    intro i j k l
    rw [e]
    simp only [Matrix.smul_apply,smul_eq_mul]
    ring
  push Not at nz
  have zero : Q=0 := by
    apply unique s (shape (by simp) (by simp))
    exact fun i => nz i
  rw [zero]
  intro i j k l
  simp


end CopyBound.Cubic
