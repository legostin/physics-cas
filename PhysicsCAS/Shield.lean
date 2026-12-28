module

public import PhysicsCAS.Structure
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Periodic completions of local quadratic responses. -/
@[expose] public section
noncomputable section
namespace ShieldLaw
open Finset

/-- A squared linear form is in the span of the identity and the exchange
matrix only if its two coefficients agree up to sign. -/
theorem axes {a b : ℝ} (h : a^2=b^2) : a=b ∨ a= -b := by
  rcases mul_eq_zero.mp (show (a-b)*(a+b)=0 by nlinarith) with u|u
  · exact Or.inl (sub_eq_zero.mp u)
  · exact Or.inr (by linarith)

/-- The universal and interaction Hessians in the two eigen-directions. -/
theorem pair (x y : ℝ) :
    (((x+y)^2/2+(x-y)^2/2)/2=(x^2+y^2)/2) ∧
    (((x+y)^2/2-(x-y)^2/2)/2=x*y) := by
  constructor <;> ring

/-- The trigonometric response agrees to second order along every ray. -/
theorem curvature (u : ℝ) :
    HasDerivAt (fun t : ℝ => 1 - Real.cos (t*u)) 0 0 ∧
    HasDerivAt (fun t : ℝ => Real.sin (t*u)*u) (u^2) 0 := by
  constructor
  · simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const u).cos.const_sub 1)
  · simpa [sq] using (((hasDerivAt_id' (0 : ℝ)).mul_const u).sin.mul_const u)

/-- A pair of opposite responses cancels the odd term but not the square. -/
theorem opposite (a b x : ℝ) :
    (a*x+b*x^2)+(a*(-x)+b*(-x)^2)=2*b*x^2 := by ring

/-- Even more copies cannot cancel the sum of squared responses if all
zeroth-order arguments coincide and one weighted response is nonzero. -/
theorem squares {n : ℕ} (w f : Fin n → ℝ) (i : Fin n)
    (hw : ∀ j, 0 < w j) (h : f i ≠ 0) :
    0 < ∑ j, w j * (f j)^2 := by
  exact sum_pos' (fun j _ => mul_nonneg (hw j).le (sq_nonneg _))
    ⟨i, mem_univ _, mul_pos (hw i) (sq_pos_of_ne_zero h)⟩

section
variable {K : Type*} [Field K]

/-- Any nontrivial character on a finite translation group has zero sum. -/
theorem cancel {n : ℕ} (f : Fin n → K) (shift : Equiv.Perm (Fin n))
    {q : K} (hq : q ≠ 1) (h : ∀ j, f (shift j)=q*f j) :
    ∑ j, f j = 0 := by
  have eq : q*(∑ j, f j) = ∑ j, f j := by
    rw [mul_sum]
    simpa only [h] using (Equiv.sum_comp shift f)
  exact (mul_eq_zero.mp (show (q-1)*(∑ j, f j)=0 by rw [sub_mul, one_mul, eq, sub_self])).resolve_left
    (sub_ne_zero.mpr hq)

/-- Orthogonality of the evaluated characters bounds their number, even
when the nodes need not form a group and the weights are nonuniform. -/
theorem dimension {m n : ℕ} (f g : Fin m → Fin n → K) {c : K}
    (hc : c ≠ 0) (dual : ∀ i j, ∑ a, g i a*f j a = if i=j then c else 0) :
    m ≤ n := by
  let H : (Fin m → K) →ₗ[K] (Fin n → K) := {
    toFun := fun x a => ∑ j, f j a * x j
    map_add' := by
      intro u v
      funext a
      simp [mul_add, sum_add_distrib]
    map_smul' := by
      intro z u
      funext a
      simp [mul_sum, mul_left_comm] }
  have hinj : Function.Injective H := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    funext i
    have z : c*x i=0 := calc
      _ = ∑ j, (∑ a, g i a*f j a)*x j := by simp [dual, ite_mul]
      _ = ∑ a, g i a * H x a := by
        simp only [H, LinearMap.coe_mk, AddHom.coe_mk, sum_mul, mul_sum, mul_assoc]
        rw [sum_comm]
      _ = 0 := by simp [hx]
    exact (mul_eq_zero.mp z).resolve_left hc
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

/-- If a translation orbit cancels, changing the weight of a single node
by a nonzero amount destroys that cancellation. -/
theorem defect {d z s : K} (hs : s=0) (hd : d ≠ 0) (hz : z ≠ 0) :
    s+d*z ≠ 0 := by simpa [hs] using mul_ne_zero hd hz

/-- A finite linear combination of cancelled harmonics still cancels. -/
theorem average {n m : ℕ} (f : Fin m → Fin n → K) (c : Fin m → K)
    (h : ∀ i, ∑ j, f i j = 0) : (∑ j, ∑ i, c i * f i j) = 0 := by
  rw [sum_comm]
  simp [← mul_sum, h]
end

abbrev Mode := ℤ × ℤ

def steps (basis : List Mode) : List Mode :=
  (0,0) :: (basis ++ basis.map fun t => (-t.1,-t.2))

def reach (basis : List Mode) : ℕ → List Mode
  | 0 => [(0,0)]
  | d+1 => ((reach basis d).flatMap
    (fun p => (steps basis).map fun q => (p.1+q.1,p.2+q.2))).eraseDups

/-- Constant or signed modes of the next factor give the entire product support. -/
theorem extend {h : List Mode} {d : ℕ} {p q : Mode}
    (hp : p ∈ reach h d) (hq : q ∈ steps h) :
    (p.1+q.1,p.2+q.2) ∈ reach h (d+1) := by
  rw [reach, List.mem_eraseDups, List.mem_flatMap]
  exact ⟨p, hp, List.mem_map.mpr ⟨q, hq, rfl⟩⟩

def removes (a b k : ℤ) (p : Mode) : Bool :=
  (p.1*b+p.2*k) % (a*b) != 0 || p.2 % b != 0

def covers (h : List Mode) (d : ℕ) (a b k : ℤ) : Bool :=
  (reach h d).all fun p => p == (0,0) || removes a b k p

def differences (h : List Mode) (d : ℕ) (cols : List Mode) : Bool :=
  let pool := reach h d
  cols.all fun p => cols.all fun q => p == q || pool.contains (p.1-q.1,p.2-q.2)

theorem geometric {K : Type*} [Field K] {x : K} {n : ℕ} (one : x^n = 1)
    (ne : x ≠ 1) : ∑ i ∈ range n, x^i = 0 := by
  have h := geom_sum_mul x n
  rw [one, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr ne)

/-- The two character values on generators satisfy y^b=1 and x^a=y^k.
Their being trivial is exactly the corresponding phase being integral. -/
theorem phase {K : Type*} [Field K] {a b k : ℕ} {p : Mode} {x y : K}
    (hy : y^b=1) (hx : x^a=y^k)
    (px : x = 1 ↔ (p.1*b+p.2*k) % (a*b) = 0)
    (py : y = 1 ↔ p.2 % b = 0)
    (h : removes a b k p = true) :
    (∑ j ∈ range a, x^j) * (∑ i ∈ range b, y^i) = 0 := by
  by_cases eq : y = 1
  · have ne : x ≠ 1 := by
      intro e
      simp [removes, px.mp e, py.mp eq] at h
    rw [eq, one_pow] at hx
    rw [geometric hx ne, zero_mul]
  · rw [geometric hy eq, mul_zero]

theorem protectedMode {h : List Mode} {d : ℕ} {p : Mode} {a b k : ℤ}
    (hc : covers h d a b k = true) (hp : p ∈ reach h d) (hn : p ≠ (0,0)) :
    removes a b k p = true := by
  simpa [hn] using (List.all_eq_true.mp hc p hp)

theorem orthogonalModes {h : List Mode} {d : ℕ} {p q : Mode} {l : List Mode}
    (hc : differences h d l = true) (hp : p ∈ l) (hq : q ∈ l) (hne : p ≠ q) :
    (p.1-q.1,p.2-q.2) ∈ reach h d := by
  have v := List.all_eq_true.mp (List.all_eq_true.mp hc p hp) q hq
  simpa [hne] using v

/-- Bound the number of nodes of any weighted rule cancelling every
nonconstant character through the requested degree. The caller supplies
the evaluated characters and their weighted duals. -/
theorem minimum {K : Type*} [Field K] {n d : ℕ} {l h : List Mode}
    (hcol : differences h d l = true) (nd : l.Nodup)
    (f g : Mode → Fin n → K) (c : K) (nz : c ≠ 0)
    (diag : ∀ p, ∑ t, g p t * f p t = c)
    (other : ∀ p q : Mode, p ≠ q → (p.1-q.1,p.2-q.2) ∈ reach h d →
      ∑ t, g p t * f q t = 0) :
    l.length ≤ n := by
  refine dimension (fun i => f (l.get i)) (fun i => g (l.get i)) nz ?_
  intro i j
  by_cases eq : i=j
  · simpa [eq] using diag (l.get j)
  have ne : l.get i ≠ l.get j := fun h => eq (List.nodup_iff_injective_get.mp nd h)
  have hd := orthogonalModes hcol (l.get_mem i) (l.get_mem j) ne
  simpa only [ite_eq_right eq] using other (l.get i) (l.get j) ne hd

/- Packed support for checking larger degrees in the kernel. -/
namespace Packed

def slot (w o : ℤ) (d : ℕ) (p : Mode) : ℤ := w*p.1 + p.2 + o*d

def safe (w o r : ℤ) (h : List Mode) : Prop :=
  ∀ p ∈ steps h, 0 ≤ slot w o 1 p ∧ -r ≤ p.2 ∧ p.2 ≤ r

def shifts (b : ℕ) (f : Mode → ℕ) : List Mode → ℕ
  | [] => 0
  | p::rest => (b <<< (f p)) ||| shifts b f rest

theorem hit {i b : ℕ} {f : Mode → ℕ} {l : List Mode} :
    (shifts b f l).testBit i = true ↔
    ∃ p ∈ l, ∃ j, b.testBit j = true ∧ i = j + f p := by
  induction l with
  | nil => simp [shifts]
  | cons a l ih =>
    rw [shifts,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true_iff,ih]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro (⟨hb,h⟩ | ⟨p,hp,j,h,hj⟩)
      · exact ⟨a, List.mem_cons_self, i-f a,h, by omega⟩
      · exact ⟨p, List.mem_cons_of_mem _ hp,j,h,hj⟩
    · rintro ⟨p,hp,j,h,hj⟩
      rcases List.mem_cons.mp hp with rfl|inl
      · exact Or.inl ⟨by omega, by rwa [show i-f p=j by omega]⟩
      · exact Or.inr ⟨p,inl,j,h,hj⟩

def image (w o : ℤ) (h : List Mode) : ℕ → ℕ
  | 0 => 1
  | d+1 => shifts (image w o h d) (fun p => (slot w o 1 p).toNat) (steps h)

theorem add (w o : ℤ) (d : ℕ) (p q : Mode) :
    slot w o (d+1) (p.1+q.1,p.2+q.2) = slot w o d p + slot w o 1 q := by
  unfold slot
  push_cast
  ring

theorem bounds {w o r : ℤ} {h : List Mode} (ok : safe w o r h)
    {d : ℕ} {p : Mode} (hp : p ∈ reach h d) :
    0 ≤ slot w o d p ∧ -(r*d) ≤ p.2 ∧ p.2 ≤ r*d := by
  induction d generalizing p with
  | zero =>
    simp only [reach, List.mem_singleton] at hp
    subst p
    simp [slot]
  | succ d ih =>
    rw [reach, List.mem_eraseDups, List.mem_flatMap] at hp
    obtain ⟨q,hq,hp⟩ := hp
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
    have hb := ih hq
    have hf := ok u hu
    rw [add]
    simp only [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    exact ⟨add_nonneg hb.1 hf.1, by omega, by omega⟩

theorem exactImage {w o r : ℤ} {h : List Mode} (ok : safe w o r h) {d i : ℕ} :
    (image w o h d).testBit i = true ↔ ∃ p ∈ reach h d, (i : ℤ) = slot w o d p := by
  induction d generalizing i with
  | zero =>
    have e : (1:ℕ).testBit i = decide (0=i) := by
      simpa using (Nat.testBit_two_pow (n:=0) (m:=i))
    simp [image, reach, e, slot, eq_comm]
  | succ d ih =>
    rw [image,hit]
    constructor
    · rintro ⟨u,hu,j,hj,rfl⟩
      obtain ⟨p,hp,eq⟩ := ih.mp hj
      exact ⟨_,extend hp hu, by rw [add,Nat.cast_add,eq,Int.toNat_of_nonneg (ok u hu).1]⟩
    · rintro ⟨p,hp,eq⟩
      rw [reach, List.mem_eraseDups, List.mem_flatMap] at hp
      obtain ⟨q,hq,hp⟩ := hp
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hp
      have hq' := Int.toNat_of_nonneg (bounds ok hq).1
      refine ⟨u,hu,(slot w o d q).toNat, ih.mpr ⟨q,hq,hq'⟩,?_⟩
      rw [add] at eq
      rw [← Int.natCast_inj, Nat.cast_add, hq', Int.toNat_of_nonneg (ok u hu).1,eq]

theorem inject {w o t : ℤ} {d : ℕ} {p q : Mode} (big : 2*t < w) (ht : 0 ≤ t)
    (hp : -t ≤ p.2 ∧ p.2 ≤ t) (hq : -t ≤ q.2 ∧ q.2 ≤ t)
    (eq : slot w o d p = slot w o d q) : p=q := by
  unfold slot at eq
  have hx : p.1 = q.1 := by
    rcases lt_trichotomy p.1 q.1 with a|a|a
    · have hl : w*(p.1+1) ≤ w*q.1 := mul_le_mul_of_nonneg_left (by omega) (by omega)
      rw [mul_add,mul_one] at hl
      omega
    · exact a
    · have hl : w*(q.1+1) ≤ w*p.1 := mul_le_mul_of_nonneg_left (by omega) (by omega)
      rw [mul_add,mul_one] at hl
      omega
  rw [hx] at eq
  exact Prod.ext hx (by omega)

end Packed

namespace Packed

def inside (w o r : ℤ) (d : ℕ) (p : Mode) : Bool :=
  decide (0 ≤ slot w o d p ∧ -(r*d) ≤ p.2 ∧ p.2 ≤ r*d)

def member (w o r : ℤ) (h : List Mode) (d : ℕ) (p : Mode) : Bool :=
  inside w o r d p && (image w o h d).testBit (slot w o d p).toNat

theorem decode {w o r : ℤ} {h : List Mode} {d : ℕ} (ok : safe w o r h)
    (large : 2*(r*d) < w) (hr : 0 ≤ r) {p : Mode}
    (m : member w o r h d p = true) : p ∈ reach h d := by
  simp only [member,inside,Bool.and_eq_true,decide_eq_true_eq] at m
  obtain ⟨q,hq,eq⟩ := (exactImage ok).mp m.2
  rw [Int.toNat_of_nonneg m.1.1] at eq
  rwa [inject large (by positivity) m.1.2 (bounds ok hq).2 eq]

def contained (w o r : ℤ) (h : List Mode) (d : ℕ) (cols : List Mode) : Bool :=
  cols.all fun p => cols.all fun q => p == q || member w o r h d (p.1-q.1,p.2-q.2)

theorem pairs {w o r : ℤ} {h l : List Mode} {d : ℕ} (ok : safe w o r h)
    (large : 2*(r*d) < w) (hr : 0 ≤ r)
    (m : contained w o r h d l = true) : differences h d l = true := by
  apply List.all_eq_true.mpr
  intro p hp
  apply List.all_eq_true.mpr
  intro q hq
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp m p hp) q hq) with a|a
  · exact Bool.or_eq_true_iff.mpr (.inl a)
  · exact Bool.or_eq_true_iff.mpr (.inr (by simpa using decode ok large hr a))

def pack (w o : ℤ) (d : ℕ) (l : List Mode) : ℕ :=
  shifts 1 (fun p => (slot w o d p).toNat) l

theorem full {w o r : ℤ} {h l : List Mode} {d : ℕ} (ok : safe w o r h)
    (large : 2*(r*d) < w) (hr : 0 ≤ r)
    (hbox : l.all (inside w o r d) = true)
    (m : image w o h d = pack w o d l) {p : Mode} (hp : p ∈ reach h d) :
    p ∈ l := by
  have b := bounds ok hp
  have v := (exactImage ok).mpr ⟨p,hp,Int.toNat_of_nonneg b.1⟩
  rw [m,pack,hit] at v
  obtain ⟨q,hq,j,hj,eq⟩ := v
  have y : (0:ℕ) = j := of_decide_eq_true (by
    rw [← Nat.testBit_two_pow]
    simpa using hj)
  have u := List.all_eq_true.mp hbox q hq
  simp only [inside,decide_eq_true_eq] at u
  rw [← y, zero_add] at eq
  have same : slot w o d p = slot w o d q := by
    rw [← Int.toNat_of_nonneg b.1,eq,Int.toNat_of_nonneg u.1]
  rwa [inject large (by positivity) b.2 u.2 same]

theorem certify {w o r a b k : ℤ} {h l : List Mode} {d : ℕ} (ok : safe w o r h)
    (large : 2*(r*d) < w) (hr : 0 ≤ r)
    (hbox : l.all (inside w o r d) = true)
    (m : image w o h d = pack w o d l)
    (test : (l.all fun p => p == (0,0) || removes a b k p) = true) :
    covers h d a b k = true := by
  exact List.all_eq_true.mpr fun p hp =>
    List.all_eq_true.mp test p (full ok large hr hbox m hp)

end Packed

def quadratic (m n x y : ℝ) : ℝ := m*(x^2-y^2)+2*n*x*y

/-- Norm of a traceless symmetric two by two matrix. -/
theorem norm {m n s : ℝ} (hs : 0 ≤ s) (h : m^2+n^2 ≤ s^2) (x y : ℝ) :
    |quadratic m n x y| ≤ s*(x^2+y^2) := by
  have hsq : (quadratic m n x y)^2 ≤ (s*(x^2+y^2))^2 := calc
    _ ≤ (m^2+n^2)*(x^2+y^2)^2 := by
      unfold quadratic
      nlinarith only [sq_nonneg (n*(x^2-y^2)-2*m*x*y)]
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right h (sq_nonneg _)
  exact le_of_sq_le_sq (by rwa [sq_abs]) (by positivity)

/-- The second derivative of the quadratic readout in normalized
coordinates. The position coordinates have already absorbed the two
frequencies a and b. -/
theorem diagonalize {m n x y u v a b f : ℝ} (h : 2*a*b*f=a^2+b^2) :
    m*(u^2-v^2-a^2*x^2+b^2*y^2) + n*(2*u*v-(a^2+b^2)*x*y) =
    quadratic m n u v - quadratic m (n*f) (a*x) (b*y) := by
  unfold quadratic
  linear_combination n*x*y*h

theorem acceleration {m n f e s x y u v : ℝ}
    (hf : 1 ≤ f) (hs : 0 ≤ s) (h : m^2+n^2 ≤ 1)
    (h2 : 1+n^2*(f^2-1) ≤ s^2)
    (budget : u^2+v^2+(x^2+y^2) ≤ e) :
    |quadratic m n u v - quadratic m (n*f) x y| ≤ s*e := by
  have pos : 0 ≤ f^2-1 := by nlinarith
  have hu : m^2+n^2 ≤ s^2 := by linarith only [h,h2,mul_nonneg (sq_nonneg n) pos]
  have hx : m^2+(n*f)^2 ≤ s^2 := by nlinarith only [h,h2]
  apply (abs_sub _ _).trans
  exact (add_le_add (norm hs hu u v) (norm hs hx x y)).trans
    (by rw [← mul_add]; exact mul_le_mul_of_nonneg_left budget hs)

/-- Rotation relative to the original exchange matrix. An equal-diagonal
mass matrix forces pure diagonal response or equal masses. -/
theorem rotation {a b c r s u v : ℝ}
    (unit : u^2+v^2=1)
    (ha : a=r*u^2+s*v^2) (hb : b=(r-s)*u*v) (hc : c=r*v^2+s*u^2) :
    (a-c)^2+4*b^2=(r-s)^2 ∧
    (a-c)^2=(r-s)^2*(u^2-v^2)^2 ∧
    (a=c → r=s ∨ u^2=v^2) := by
  have diff : a-c=(r-s)*(u^2-v^2) := by rw [ha,hc]; ring
  refine ⟨?_, by rw [diff,mul_pow], ?_⟩
  · rw [diff,hb]
    linear_combination (r-s)^2*(u^2+v^2+1)*unit
  · intro eq
    rw [eq,sub_self] at diff
    rcases mul_eq_zero.mp diff.symm with h|h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (sub_eq_zero.mp h)

theorem fixed {f n : ℝ} (h : f=1 ∨ n=0) : 1+n^2*(f^2-1)=1 := by
  rcases h with rfl|rfl <;> ring

theorem angleLimit {b e n q f g : ℝ}
    (hf : 1 ≤ f) (hg : f ≤ g) (hn : n^2 ≤ q)
    (necessary : b^2 ≤ e^2*(1+n^2*(f^2-1))) :
    b^2 ≤ e^2*(1+q*(g^2-1)) := by
  apply necessary.trans
  gcongr
  all_goals nlinarith

end ShieldLaw
