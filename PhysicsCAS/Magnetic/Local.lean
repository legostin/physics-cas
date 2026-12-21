module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Topology.Separation.Connected
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
Local complex argument, section 2 of research/002b-local-rigidity.md.
We start after the choice of a holomorphic cube root and the derivation
of the scalar ODEs. Here deriv means the ordinary complex derivative.
The scaled derivative of g in the paper is f * deriv g.
-/

@[expose] public section
noncomputable section
namespace PhysicsCAS.Magnetic.Local

open scoped ComplexConjugate Topology
open Filter

abbrev Fn := ℂ → ℂ

def S (a b r : ℂ) := conj a * r + conj b - r^2
def U (a b r : ℂ) := 6*r^2 + 3*S a b r + b
def V (a r : ℂ) := 5*r + a

def bound (a b r : ℂ) :=
  3*r^2 + (6*a + 8*conj a)*r + a^2 + b + 8*conj b

def other (a b r : ℂ) :=
  r * U a b r + (6*r + 3*conj a)*S a b r + b*V a r

def symbol (f A : Fn) (z : ℂ) := f z ^ 3 * A z
def first (f r A H : Fn) (z : ℂ) := f z ^ 2 * (3*r z * A z + H z)
def second (f r A H : Fn) (a b z : ℂ) := f z * (U a b (r z) * A z + V a (r z) * H z)

variable {s : Set ℂ} {f r A H : Fn} {a b z : ℂ}

/-- One component A of the column and its scaled derivative H.
The parameters a,b are constant on this disk. -/
structure Column (s : Set ℂ) (f r A H : Fn) (a b : ℂ) : Prop where
  nz : ∀ z ∈ s, f z ≠ 0
  df : ∀ z ∈ s, HasDerivAt f (r z) z
  dr : ∀ z ∈ s, HasDerivAt r (S a b (r z) / f z) z
  dA : ∀ z ∈ s, HasDerivAt A (H z / f z) z
  dH : ∀ z ∈ s, HasDerivAt H ((a*H z + b*A z) / f z) z
  polynomial : ∀ z ∈ s, deriv (deriv (deriv (symbol f A))) z = 0

theorem Column.one (col : Column s f r A H a b) (hz : z ∈ s) :
    HasDerivAt (symbol f A) (first f r A H z) z := by
  have hn := col.nz z hz
  apply (((col.df z hz).pow 3).mul (col.dA z hz)).congr_deriv
  simp only [first, Pi.pow_apply]
  field_simp
  ring

theorem Column.two (col : Column s f r A H a b) (hz : z ∈ s) :
    HasDerivAt (first f r A H) (second f r A H a b z) z := by
  have hn := col.nz z hz
  have h := (((col.dr z hz).const_mul 3).mul (col.dA z hz)).add (col.dH z hz)
  apply (((col.df z hz).pow 2).mul h).congr_deriv
  simp only [second, U, V, Pi.pow_apply, Pi.add_apply, Pi.mul_apply]
  field_simp
  ring

theorem Column.three (col : Column s f r A H a b) (hz : z ∈ s) :
    HasDerivAt (second f r A H a b)
      (other a b (r z) * A z + bound a b (r z) * H z) z := by
  have hn := col.nz z hz
  have hr := col.dr z hz
  have hs := (((hr.const_mul (conj a)).add_const (conj b)).sub (hr.pow 2))
  have hu := ((((hr.pow 2).const_mul 6).add (hs.const_mul 3)).add_const b)
  have hv := (hr.const_mul 5).add_const a
  have h := (hu.mul (col.dA z hz)).add (hv.mul (col.dH z hz))
  apply ((col.df z hz).mul h).congr_deriv
  simp only [other, U, V, S, bound, Pi.pow_apply, Pi.add_apply, Pi.mul_apply, Pi.sub_apply]
  field_simp
  ring

theorem Column.relation (col : Column s f r A H a b) (ho : IsOpen s) (hz : z ∈ s) :
    other a b (r z) * A z + bound a b (r z) * H z = 0 := by
  have h1 : deriv (symbol f A) =ᶠ[𝓝 z] first f r A H :=
    eventually_of_mem (ho.mem_nhds hz) fun w hw => (col.one hw).deriv
  have h2 : deriv (first f r A H) =ᶠ[𝓝 z] second f r A H a b :=
    eventually_of_mem (ho.mem_nhds hz) fun w hw => (col.two hw).deriv
  exact (col.three hz).deriv.symm.trans
    (((h1.deriv.trans h2).deriv_eq).symm.trans (col.polynomial z hz))


/-- A preconnected image contained in the root set of (7) is a singleton. -/
theorem constant_root (hc : IsPreconnected s) (hr : ContinuousOn r s)
    (hz : z ∈ s) (hp : ∀ w ∈ s, bound a b (r w) = 0) :
    ∀ w ∈ s, r w = r z := by
  have hi := hc.image r hr
  have hfin : (r '' s).Finite := by
    refine ((Set.finite_singleton (-(6*a+8*conj a)/3 - r z)).insert (r z)).subset ?_
    rintro _ ⟨w, hw, rfl⟩
    have h₁ := hp w hw
    have h₂ := hp z hz
    unfold bound at h₁ h₂
    have h : (r w-r z)*(r w-(-(6*a+8*conj a)/3-r z)) = 0 := by
      linear_combination (h₁-h₂)/3
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h)
  intro w hw
  by_contra he
  exact hi.infinite_of_nontrivial ⟨r w, ⟨w,hw,rfl⟩, r z, ⟨z,hz,rfl⟩, he⟩ hfin

/-- In the normalized row (1,l), the ratio l is nowhere complex differentiable
because its antiholomorphic derivative is nonzero on the chosen disk. -/
theorem rank_two_impossible {C K l : Fn}
    (ho : IsOpen s) (hc : IsPreconnected s) (hne : s.Nonempty)
    (col₁ : Column s f r A H a b) (col₂ : Column s f r C K a b)
    (det : ∀ w ∈ s, A w*K w - C w*H w ≠ 0)
    (ratio : ∀ w ∈ s, ¬DifferentiableAt ℂ l w)
    (row : ∀ w ∈ s, H w + l w*K w = conj (r w)*(A w + l w*C w)) : False := by
  obtain ⟨z,hz⟩ := hne
  have roots : ∀ w ∈ s, bound a b (r w) = 0 := by
    intro w hw
    have h : (A w*K w - C w*H w) * bound a b (r w) = 0 := by
      linear_combination A w * col₂.relation ho hw - C w * col₁.relation ho hw
    exact (mul_eq_zero.mp h).resolve_left (det w hw)
  have cont : ContinuousOn r s := fun w hw => (col₁.dr w hw).continuousAt.continuousWithinAt
  have const := constant_root hc cont hz roots
  have he : ∀ w ∈ s, l w * (K w - conj (r z)*C w) = conj (r z)*A w - H w := by
    intro w hw
    have h := row w hw
    rw [const w hw] at h
    linear_combination h
  have hk : K z - conj (r z)*C z ≠ 0 := by
    intro eq
    apply det z hz
    linear_combination (A z + l z*C z) * eq - C z * he z hz
  have ha := ((col₁.dA z hz).const_mul (conj (r z))).sub (col₁.dH z hz)
  have hb := (col₂.dH z hz).sub ((col₂.dA z hz).const_mul (conj (r z)))
  apply ratio z hz
  apply (ha.differentiableAt.div hb.differentiableAt hk).congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds hz, hb.continuousAt.eventually_ne hk] with w hw hw'
  exact (eq_div_iff hw').mpr (he w hw)


/-- In the rank-one case r is constant, and the scaled column derivative
is the conjugate of r times the column. -/
theorem rank_one_derivative {c : ℂ} (ho : IsOpen s) (hz : z ∈ s)
    (hn : ∀ w ∈ s, f w ≠ 0) (hf : ∀ w ∈ s, HasDerivAt f c w)
    (hA : ∀ w ∈ s, HasDerivAt A (conj c*A w/f w) w) :
    deriv (deriv (symbol f A)) z = f z * (3*c + conj c) * (2*c + conj c) * A z := by
  have he : deriv (symbol f A) =ᶠ[𝓝 z] fun w => f w ^ 2 * ((3*c + conj c) * A w) := by
    filter_upwards [ho.mem_nhds hz] with w hw
    have hnw := hn w hw
    apply HasDerivAt.deriv
    apply (((hf w hw).pow 3).mul (hA w hw)).congr_deriv
    simp only [Pi.pow_apply]
    field_simp
    ring
  rw [he.deriv_eq]
  have hnz := hn z hz
  apply HasDerivAt.deriv
  apply (((hf z hz).pow 2).mul ((hA z hz).const_mul (3*c + conj c))).congr_deriv
  simp only [Pi.pow_apply]
  field_simp
  ring

private theorem factors_ne {c : ℂ} (hn : c ≠ 0) : 3*c+conj c ≠ 0 ∧ 2*c+conj c ≠ 0 := by
  constructor
  · intro h
    have hh := congrArg (conj : ℂ → ℂ) h
    simp only [map_add, map_mul, map_ofNat, starRingEnd_self_apply, map_zero] at hh
    apply hn
    linear_combination (3*h-hh)/8
  · intro h
    have hh := congrArg (conj : ℂ → ℂ) h
    simp only [map_add, map_mul, map_ofNat, starRingEnd_self_apply, map_zero] at hh
    apply hn
    linear_combination (2*h-hh)/3

private theorem const_of_zero {g : Fn} (ho : IsOpen s) (hc : IsPreconnected s)
    (h : ∀ w ∈ s, HasDerivAt g 0 w) {w : ℂ} (hw : w ∈ s) (hz : z ∈ s) : g w = g z :=
  ho.is_const_of_deriv_eq_zero hc (fun v hv => (h v hv).differentiableAt.differentiableWithinAt)
    (fun v hv => (h v hv).deriv) hw hz

theorem rank_one_impossible {C : Fn} {c : ℂ} {u v : ℝ} {l m : ℂ → ℝ}
    (ho : IsOpen s) (hc : IsPreconnected s) (hne : s.Nonempty)
    (hn : ∀ w ∈ s, f w ≠ 0) (hf : ∀ w ∈ s, HasDerivAt f c w)
    (hA : ∀ w ∈ s, HasDerivAt A (conj c*A w/f w) w)
    (hC : ∀ w ∈ s, HasDerivAt C (conj c*C w/f w) w)
    (hu : ∀ w ∈ s, deriv (deriv (symbol f A)) w = (u : ℂ))
    (hv : ∀ w ∈ s, deriv (deriv (symbol f C)) w = (v : ℂ))
    (ind : ∀ d e : ℝ, (∀ w ∈ s, (d : ℂ)*symbol f A w + (e : ℂ)*symbol f C w = 0) →
      d = 0 ∧ e = 0)
    (row : ∀ w ∈ s, (l w : ℂ)*A w + (m w : ℂ)*C w = conj (f w))
    (varies : ¬ ∀ w ∈ s, ∀ z ∈ s, l w = l z ∧ m w = m z) : False := by
  by_cases h : c = 0
  · subst c
    have h₁ : ∀ w ∈ s, HasDerivAt A 0 w := by simpa using hA
    have h₂ : ∀ w ∈ s, HasDerivAt C 0 w := by simpa using hC
    apply varies
    intro w hw z hz
    have hd := row w hw
    rw [const_of_zero ho hc h₁ hw hz, const_of_zero ho hc h₂ hw hz,
      const_of_zero ho hc hf hw hz] at hd
    have he : ∀ t ∈ s, ((l w - l z : ℝ) : ℂ)*symbol f A t +
        ((m w - m z : ℝ) : ℂ)*symbol f C t = 0 := by
      intro t ht
      unfold symbol
      rw [const_of_zero ho hc h₁ ht hz, const_of_zero ho hc h₂ ht hz]
      simp only [Complex.ofReal_sub]
      linear_combination f t ^ 3 * (hd - row z hz)
    have hh := ind _ _ he
    exact ⟨sub_eq_zero.mp hh.1, sub_eq_zero.mp hh.2⟩
  · obtain ⟨hp,hq⟩ := factors_ne h
    have hK : ∀ w ∈ s, f w * (3*c+conj c) * (2*c+conj c) ≠ 0 :=
      fun w hw => mul_ne_zero (mul_ne_zero (hn w hw) hp) hq
    have eqA (w : ℂ) (hw : w ∈ s) :=
      (rank_one_derivative ho hw hn hf hA).symm.trans (hu w hw)
    have eqC (w : ℂ) (hw : w ∈ s) :=
      (rank_one_derivative ho hw hn hf hC).symm.trans (hv w hw)
    have hvu := ind v (-u) (by
      intro w hw
      apply (mul_eq_zero.mp (show (f w * (3*c+conj c) * (2*c+conj c)) *
          ((v : ℂ)*symbol f A w + ((-u : ℝ) : ℂ)*symbol f C w) = 0 by
        rw [Complex.ofReal_neg]
        unfold symbol
        linear_combination (v : ℂ)*f w^3*eqA w hw - (u : ℂ)*f w^3*eqC w hw)).resolve_left
        (hK w hw))
    obtain ⟨z,hz⟩ := hne
    have hzA := eqA z hz
    have hzC := eqC z hz
    rw [neg_eq_zero.mp hvu.2, Complex.ofReal_zero] at hzA
    rw [hvu.1, Complex.ofReal_zero] at hzC
    have bad := row z hz
    rw [(mul_eq_zero.mp hzA).resolve_left (hK z hz),
        (mul_eq_zero.mp hzC).resolve_left (hK z hz)] at bad
    exact hn z hz (by simpa using bad.symm)

end PhysicsCAS.Magnetic.Local
