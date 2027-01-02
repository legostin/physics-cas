module

public import PhysicsCAS.BeamScale

/-! Arbitrarily weak, nonflat, smooth vacuum and pure electromagnetic waves with one common transfer and no transverse conjugate points. -/
@[expose] public section
noncomputable section
namespace Beam
open Set Real MeasureTheory Filter
open scoped ContDiff Topology
set_option maxHeartbeats 2300000

open Pulse (Mat)
variable {n d e a D : ℝ} {f g k E : ℝ → ℝ} {M : Mat}

def Light (k E : ℝ → ℝ) (D : ℝ) : Prop :=
  ∀ t, |k t|<D ∧ |E t|<D ∧ E t^2<D

structure Realized (n e a : ℝ) (f g k E : ℝ → ℝ) (M : Mat) : Prop where
  matching : Twins k E M
  entry : M.c<0
  profiles : ∃ b v c u, Gauge (weight f e) b v c u ∧
    k=tide b c u (strain f e) ∧ E=wave b c u (source f g n e a) ∧
    M=matrix (b 1) (v 1) c (prim (mean f e) 1)

theorem Regular.realize (b : Regular n e a g) (h : Gate n f g)
    (v : output g e a=prim (mean f e) 1) : ∃ k E M, Realized n e a f g k E M := by
  have r := weightSmooth h.fs e
  have p : ∀ s, 0≤weight f e s := fun s => sq_nonneg _
  obtain ⟨w,y,c,u,st⟩ := gauge r (weightOff h _) p
  have x := pairs st (b.triple h v)
  exact ⟨_,_,_,x,st.kick r.continuous p (h.hit b.size) _,⟨w,y,c,u,st,rfl,rfl,rfl⟩⟩

theorem realize (b : Budget n e d) (h : Gate n f g) :
    ∃! a, a ∈ Ioc (0:ℝ) d ∧ output g e a=prim (mean f e) 1 ∧
      ∃ k E M, Realized n e a f g k E M := by
  obtain ⟨a,⟨ha,v⟩,l⟩ := tune b h
  exact ⟨a,⟨ha,v,(b.regular h (Ioc_subset_Icc_self ha)).realize h v⟩,
    fun z m => l z ⟨m.1,m.2.1⟩⟩

def Gentle (f : ℝ → ℝ) (e D : ℝ) : Prop :=
  ∀ s ∈ Icc (0:ℝ) 1, |e*deriv f s|<D/2 ∧ |e*deriv f s|<1/2 ∧
    |e*deriv (deriv f) s|<D

theorem Realized.light (y : Realized n e a f g k E M) (b : Budget n e d) (h : Gate n f g)
    (ha : a ∈ Icc 0 d) (hD : 0<D) (m : Gentle f e D) : Light k E D := by
  obtain ⟨j,v,c,u,r,rfl,rfl,_⟩ := y.profiles
  have low : ∀ s ∈ Icc (0:ℝ) 1, weight f e s≤1/2 := by
    intro s hs
    have t := (m s hs).2.1
    rw [weight]
    nlinarith [abs_nonneg (e*deriv f s),sq_abs (e*deriv f s)]
  intro t
  let s := u.symm t
  by_cases hs : s ∈ Icc (0:ℝ) 1
  · have v0 := r.attenuation (weightSmooth h.fs e).continuous (fun _ => sq_nonneg _) low hs
    let z := j s^2/c
    have zp : 0<z := v0.1
    have zl : z^2≤1 := by have z1 : z≤1 := v0.2; nlinarith
    obtain ⟨p,q,l⟩ := m s hs
    have x := factorBound b h ha s
    have y0 : (z*source f g n e a s)^2≤2*(e*deriv f s)^2 := by
      rw [mul_pow,sourceSquare b h ha,weight]
      calc
        _ ≤ 1*((e*deriv f s)^2*2) := mul_le_mul zl
            (mul_le_mul_of_nonneg_left x.2.le (sq_nonneg _))
            (mul_nonneg (sq_nonneg _) x.1.le) zero_le_one
        _ = _ := by ring
    change |z^2*(e*deriv (deriv f) s)|<D ∧ |z*source f g n e a s|<D ∧
        (z*source f g n e a s)^2<D
    refine ⟨?_,?_,?_⟩
    · rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) zl) l
    · nlinarith [sq_abs (z*source f g n e a s),sq_abs (e*deriv f s),abs_nonneg (e*deriv f s)]
    nlinarith [sq_abs (e*deriv f s),abs_nonneg (e*deriv f s),
      mul_lt_mul_of_pos_right q (by linarith : 0<D/2)]
  have o : s≤0 ∨ 1≤s := by
    rw [mem_Icc,not_and_or] at hs
    rcases hs with hs|hs <;> [left;right] <;> linarith
  simp [tide,wave,strainOff h e (u.symm t) o,sourceOff h e a (u.symm t) o,hD]

theorem smallEnough (h : ContDiff ℝ ∞ f) (hD : 0<D) :
    ∃ e, 0<e ∧ e≤1 ∧ Gentle f e D := by
  obtain ⟨A,p⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn
    (next h).continuous.continuousOn
  obtain ⟨B,q⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn
    (next (next h)).continuous.continuousOn
  let k := max (max A B) 1
  let l := min D 1
  have kl : 1≤k := le_max_right _ _
  have kp : 0<k := by linarith
  have lp : 0<l := lt_min hD zero_lt_one
  have ld : l≤D := min_le_left _ _
  have lu : l≤1 := min_le_right _ _
  let e := l/(4*k)
  have pos : 0<e := by unfold e; positivity
  have c : e*k=l/4 := by unfold e; field_simp
  refine ⟨e,pos,by nlinarith,?_⟩
  intro t ht
  have a := (p t ht).trans ((le_max_left _ B).trans (le_max_left _ (1:ℝ)))
  have x := (q t ht).trans ((le_max_right A _).trans (le_max_left _ (1:ℝ)))
  rw [Real.norm_eq_abs] at a x
  rw [abs_mul,abs_mul,abs_of_pos pos]
  have y : e*|deriv f t|≤e*k := mul_le_mul_of_nonneg_left a pos.le
  have z : e*|deriv (deriv f) t|≤e*k := mul_le_mul_of_nonneg_left x pos.le
  exact ⟨by linarith,by linarith,by linarith⟩

/-- The upper bound is in a single fixed affine frame. The separation
between the two flat cuts stays exactly four as D tends to zero. -/
theorem weak (hD : 0<D) :
    ∃ k E M, Twins k E M ∧ M.c<0 ∧ Light k E D := by
  have h := makeGate (by norm_num : (4:ℝ)≤37)
  obtain ⟨e,he,l,j⟩ := smallEnough h.fs hD
  obtain ⟨d,b⟩ := (budgets (n:=37) he l).mpr (by nlinarith)
  obtain ⟨a,⟨g,_,k,E,M,r⟩,_⟩ := realize b h
  exact ⟨k,E,M,r.matching,r.entry,r.light b h (Ioc_subset_Icc_self g) hD j⟩

end Beam
