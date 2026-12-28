module

public import PhysicsCAS.Shield
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! A single exponential matter scale on an eight-sector translation orbit. -/
@[expose] public section
noncomputable section
namespace VacuumLaw

open Real
set_option maxHeartbeats 2500000

/-- Second derivative along one arbitrary straight line through a single sector. -/
theorem exponential {f g : ℝ → ℝ} {t d : ℝ}
    (hf : HasDerivAt f (g t) t) (hg : HasDerivAt g d t) :
    HasDerivAt (fun x => Real.exp (f x) * g x) (Real.exp (f t)*(g t^2+d)) t := by
  convert hf.exp.mul hg using 1
  ring

def argument (a b i j u v t : ℝ) : ℝ :=
  a*Real.cos (i+u*t) + b*Real.cos (j+v*t)
def rate (a b i j u v t : ℝ) : ℝ :=
  -a*u*Real.sin (i+u*t)-b*v*Real.sin (j+v*t)

theorem argumentRate (a b i j u v t : ℝ) :
    HasDerivAt (argument a b i j u v) (rate a b i j u v t) t := by
  unfold argument rate
  convert ((((hasDerivAt_id' t).const_mul u).const_add i).cos.const_mul a).add
    ((((hasDerivAt_id' t).const_mul v).const_add j).cos.const_mul b) using 1
  ring

theorem second (a b i j u v : ℝ) :
    HasDerivAt (fun t => Real.exp (argument a b i j u v t)*rate a b i j u v t)
      (Real.exp (a*Real.cos i+b*Real.cos j)*
       ((a*u*Real.sin i+b*v*Real.sin j)^2-(a*u^2*Real.cos i+b*v^2*Real.cos j))) 0 := by
  have h : HasDerivAt (rate a b i j u v) (-(a*u^2*Real.cos i+b*v^2*Real.cos j)) 0 := by
    unfold rate
    convert ((((hasDerivAt_id' (0:ℝ)).const_mul u).const_add i).sin.const_mul (-a*u)).sub
      ((((hasDerivAt_id' (0:ℝ)).const_mul v).const_add j).sin.const_mul (b*v)) using 1
    simp only [mul_zero,add_zero]
    ring
  convert exponential (argumentRate a b i j u v 0) h using 1
  simp only [argument,rate,mul_zero,add_zero]
  ring

def xx (a r x y c : ℝ) : ℝ := 2*a*(a*(1+c)-x-r*y)
def yy (b r x y c : ℝ) : ℝ := 2*b*(b*(1+c)-x+r*y)
def xy (a b c : ℝ) : ℝ := 2*a*b*(c-1)

/-- Sum over two opposite extrema, two zero-cosine nodes, and the two
equal-curvature pairs at mixed cosines. For the reflected orbit use −v. -/
def orbit (a b r u v : ℝ) : ℝ :=
  let s := a+b
  let d := (a-b)*r/2
  let x := a*u^2+b*v^2
  let y := (a*u^2-b*v^2)*r/2
  let z := (a*u+b*v)^2/2
  (-x)*Real.exp s+x*Real.exp (-s)+2*(a*u-b*v)^2+
    2*(z-y)*Real.exp d+2*(z+y)*Real.exp (-d)

theorem collapse (a b r u v : ℝ) :
    let x := Real.sinh (a+b)
    let y := Real.sinh ((a-b)*r/2)
    let c := Real.cosh ((a-b)*r/2)
    orbit a b r u v = xx a r x y c*u^2+2*xy a b c*u*v+yy b r x y c*v^2 := by
  simp only [orbit,xx,xy,yy,Real.sinh_eq,Real.cosh_eq]
  ring

def weight (c t : ℝ) : ℝ := (Real.sinh t-t)*(t*c-Real.sinh t)

theorem det (a b r : ℝ) (hr : r^2=2) :
    let s := a+b
    let d := (a-b)*r/2
    let x := Real.sinh s
    let y := Real.sinh d
    let c := Real.cosh d
    xx a r x y c*yy b r x y c - (xy a b c)^2 =
    4*a*b*(2*weight c d-weight c s) := by
  simp only [xx,yy,xy,weight]
  linear_combination (2*a*b*(Real.cosh ((a-b)*r/2)*(a-b)^2 - 2*(Real.sinh ((a-b)*r/2))^2))*hr

theorem evenWeight (c t : ℝ) : weight c |t| = weight c t := by
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h]
  · simp only [weight,abs_of_nonpos h, Real.sinh_neg]; ring

/-- Strict upper bound for every secant of sinh on the positive half-line. -/
theorem upper {x y : ℝ} (hx : 0 ≤ x) (hy : x < y) :
    Real.sinh y-Real.sinh x < (y-x)*Real.cosh y := by
  obtain ⟨c,hc,eq⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh hy
    Real.continuous_sinh.continuousOn (fun t _ => Real.hasDerivAt_sinh t)
  have h : Real.cosh c < Real.cosh y := by
    rw [Real.cosh_lt_cosh,abs_of_pos (hx.trans_lt hc.1),abs_of_pos (hx.trans_lt hy)]
    exact hc.2
  rw [eq, div_lt_iff₀ (sub_pos.mpr hy),mul_comm] at h
  exact h

theorem right {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    0 ≤ x*Real.cosh y - Real.sinh x := by
  rcases hx.eq_or_lt with e|p
  · simp [←e]
  have a := upper (x:=0) le_rfl p
  rw [sinh_zero,sub_zero,sub_zero] at a
  have le := Real.cosh_strictMonoOn.monotoneOn hx (hx.trans hy) hy
  exact sub_nonneg.mpr (a.le.trans (mul_le_mul_of_nonneg_left le hx))

theorem sign {x y : ℝ} (hy : 0 < y) (hx : 0 ≤ x) (le : x ≤ y) :
    0 < 2*weight (Real.cosh y) y-weight (Real.cosh y) x := by
  have a := upper (x:=0) le_rfl hy
  rw [sinh_zero,sub_zero,sub_zero] at a
  have pos : 0 < weight (Real.cosh y) y :=
    mul_pos (sub_pos.mpr (Real.self_lt_sinh_iff.mpr hy)) (sub_pos.mpr a)
  have ha : x*Real.cosh y - Real.sinh x ≤ y*Real.cosh y - Real.sinh y := by
    rcases le.eq_or_lt with e|h
    · rw [e]
    · linarith [upper hx h]
  have cmp : weight (Real.cosh y) x ≤ weight (Real.cosh y) y :=
    mul_le_mul (Real.sinh_sub_id_strictMono.monotone le) ha (right hx le)
      (sub_nonneg.mpr (Real.self_le_sinh_iff.mpr hy.le))
  linarith

theorem saddle {a b r : ℝ} (hr : r^2=2) (hab : a*b<0)
    (strong : |a+b| ≤ |(a-b)*r/2|) :
    let x := Real.sinh (a+b)
    let y := Real.sinh ((a-b)*r/2)
    let c := Real.cosh ((a-b)*r/2)
    xx a r x y c*yy b r x y c-(xy a b c)^2 < 0 := by
  have hn : 0 < |(a-b)*r/2| := by
    have ha : a-b≠0 := sub_ne_zero.mpr (fun h => by rw [h] at hab; nlinarith)
    exact abs_pos.mpr (div_ne_zero (mul_ne_zero ha (by nlinarith)) (by norm_num))
  have hp := sign hn (abs_nonneg _) strong
  rw [Real.cosh_abs,evenWeight,evenWeight] at hp
  dsimp only
  rw [det a b r hr]
  exact mul_neg_of_neg_of_pos (by linarith) hp

theorem hierarchy {k d r : ℝ} (scale : 0 < k) (coupling : 2 ≤ d^2) (hr : r^2=2) :
    let a := k*(d-1)
    let b := -k*(d+1)
    a*b<0 ∧ |a+b|≤|(a-b)*r/2| := by
  dsimp only
  constructor
  · have p := mul_lt_mul_of_pos_left (show 1 < d^2 by linarith) (sq_pos_of_pos scale)
    nlinarith only [p]
  · have t := mul_le_mul_of_nonneg_left coupling (sq_nonneg k)
    rw [← sq_le_sq, div_pow, mul_pow,hr]
    nlinarith only [t]

/-- Coefficient of the second derivative when the cosine and sine
values in the two angles are (i,m) and (j,n). -/
def cell (a b u v i j m n : ℝ) : ℝ :=
  Real.exp (a*i+b*j)*((a*u*m+b*v*n)^2-(a*u^2*i+b*v^2*j))

theorem collect (a b r u v : ℝ) (hr : r^2=2) :
    cell a b u v 1 1 0 0 +
    cell a b u v (r/2) (-r/2) (r/2) (r/2) +
    cell a b u v 0 0 1 (-1) +
    cell a b u v (-r/2) (r/2) (r/2) (r/2) +
    cell a b u v (-1) (-1) 0 0 +
    cell a b u v (-r/2) (r/2) (-r/2) (-r/2) +
    cell a b u v 0 0 (-1) 1 +
    cell a b u v (r/2) (-r/2) (-r/2) (-r/2) =
    orbit a b r u v := by
  simp only [cell, orbit, mul_zero, add_zero, Real.exp_zero, mul_one,
    show a*(-1)+b*(-1) = -(a+b) by ring,
    show a*(r/2)+b*(-r/2) = (a-b)*r/2 by ring,
    show a*(-r/2)+b*(r/2) = -((a-b)*r/2) by ring]
  linear_combination ((a*u+b*v)^2/2*
    (Real.exp ((a-b)*r/2)+Real.exp (-((a-b)*r/2)))) * hr

theorem massRatio {a b c p q u v g : ℝ} (unit : u^2+v^2=1)
    (ha : a=p^2*u^2+q^2*v^2) (hb : b=(p^2-q^2)*u*v)
    (hc : c=p^2*v^2+q^2*u^2) (hf : 2*p*q*g=p^2+q^2) :
    a*c-b^2=p^2*q^2 ∧
    4*(a*c-b^2)*(1+(u^2-v^2)^2*(g^2-1))=4*(a*c-b^2)+(a-c)^2 := by
  have h : a*c-b^2=p^2*q^2 := by
    rw [ha,hb,hc]
    linear_combination p^2*q^2*(u^2+v^2+1)*unit
  have hd := (ShieldLaw.rotation unit ha hb hc).2.1
  refine ⟨h,?_⟩
  rw [h,hd]
  linear_combination (u^2-v^2)^2*(2*p*q*g+p^2+q^2)*hf

/-- Necessary test on the original mass entries, including equal frequencies. -/
theorem screen {a b c p q u v g x y w z β e : ℝ} (unit : u^2+v^2=1)
    (ha : a=p^2*u^2+q^2*v^2) (hb : b=(p^2-q^2)*u*v)
    (hc : c=p^2*v^2+q^2*u^2) (hf : 2*p*q*g=p^2+q^2)
    (hp : 0 < p) (hq : 0 < q)
    (budget : w^2+z^2+(x^2+y^2) ≤ e) (d : 0 ≤ β)
    (need : β ≤ |ShieldLaw.quadratic (2*u*v) (u^2-v^2) w z -
      ShieldLaw.quadratic (2*u*v) ((u^2-v^2)*g) x y|) :
    4*(a*c-b^2)*(β^2-e^2) ≤ (a-c)^2*e^2 := by
  obtain ⟨hd,eq⟩ := massRatio unit ha hb hc hf
  have h : 1 ≤ g := le_of_mul_le_mul_left
    (show 2*p*q*1 ≤ 2*p*q*g by rw [hf]; nlinarith [sq_nonneg (p-q)]) (by positivity)
  have h1 : (2*u*v)^2+(u^2-v^2)^2 ≤ 1 := by
    rw [show (2*u*v)^2+(u^2-v^2)^2=(u^2+v^2)^2 by ring,unit];norm_num
  have h2 : 0 ≤ 1+(u^2-v^2)^2*(g^2-1) := by
    have : 0 ≤ g^2-1 := by nlinarith
    positivity
  have h3 := need.trans (ShieldLaw.acceleration h (Real.sqrt_nonneg _) h1
    (Real.sq_sqrt h2).ge budget)
  have h4 := pow_le_pow_left₀ d h3 2
  rw [mul_pow,Real.sq_sqrt h2] at h4
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 4*(a*c-b^2) by rw [hd]; positivity)
  rw [←mul_assoc,eq] at h5
  linarith only [h5]

/-- Equal diagonal entries for any independently reflection-invariant
angular Hessian in the sum and difference frame. -/
theorem reflection {a b c : ℝ}
    (symm : ∀ u v : ℝ, a*u^2+2*b*u*v+c*v^2 = a*u^2+2*b*u*(-v)+c*(-v)^2) :
    b=0 ∧ a+2*b+c=a-2*b+c := by
  constructor <;> linarith [symm 1 1]

/-- Change of angular coordinates and overall sign preserve a saddle. -/
theorem scaled (a b c z : ℝ) (hn : z≠0) (h : a*c-b^2<0) :
    (z*(a+2*b+c))*(z*(a-2*b+c))-(z*(c-a))^2 < 0 := by
  convert mul_neg_of_pos_of_neg (show 0 < 4*z^2 by positivity) h using 1
  ring

def sector (a b u v i j : ℝ) : ℝ :=
  cell a b u v (Real.cos i) (Real.cos j) (Real.sin i) (Real.sin j)

theorem derivative (a b u v i j : ℝ) :
    HasDerivAt (fun t => Real.exp (argument a b i j u v t)) (Real.exp
      (argument a b i j u v 0)*rate a b i j u v 0) 0 ∧
    HasDerivAt (fun t => Real.exp (argument a b i j u v t)*rate a b i j u v t)
      (sector a b u v i j) 0 :=
  ⟨(argumentRate a b i j u v 0).exp,second a b i j u v⟩

theorem reflected (a b u v i j : ℝ) :
    sector a b u v i (-j) = sector a b u (-v) i j := by
  simp only [sector,cell,Real.sin_neg,Real.cos_neg]
  ring

def eight (a b u v : ℝ) : ℝ :=
  let p := Real.pi/4
  sector a b u v 0 0 +
  sector a b u v p (3*p) +
  sector a b u v (2*p) (-2*p) +
  sector a b u v (3*p) p +
  sector a b u v Real.pi Real.pi +
  sector a b u v (-3*p) (-p) +
  sector a b u v (-2*p) (2*p) +
  sector a b u v (-p) (-3*p)

theorem angles (a b u v : ℝ) : eight a b u v = orbit a b (Real.sqrt 2) u v := by
  have h2 : 2*(Real.pi/4) = Real.pi/2 := by ring
  have h3 : 3*(Real.pi/4) = Real.pi - Real.pi/4 := by ring
  rw [← collect a b (Real.sqrt 2) u v (Real.sq_sqrt (by norm_num))]
  simp only [eight,sector, show ∀ p : ℝ, -2*p=-(2*p) by intro p; ring,
    show ∀ p : ℝ, -3*p=-(3*p) by intro p; ring,
    h2,h3,Real.cos_zero,Real.sin_zero,Real.cos_neg,Real.sin_neg,
    Real.cos_pi,Real.sin_pi,Real.sin_pi_sub,Real.cos_pi_sub,Real.cos_pi_div_four,
    Real.sin_pi_div_four,Real.sin_pi_div_two,Real.cos_pi_div_two,neg_div]

/-- Exact directional curvatures and determinant of the complete exponential
sum. No small-argument approximation and no rationality hypothesis. -/
theorem octagon {k D : ℝ} (hk : 0 < k) (hd : 2 ≤ D^2) :
    let a := k*(D-1)
    let b := -k*(D+1)
    ∃ A B C : ℝ, A*C-B^2 < 0 ∧
      ∀ u v : ℝ, eight a b u v=A*u^2+2*B*u*v+C*v^2 := by
  have hr : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  obtain ⟨p,q⟩ := hierarchy hk hd hr
  exact ⟨_,_,_,saddle hr p q,fun u v => (angles _ _ u v).trans (collapse _ _ _ u v)⟩

/-- The loose upper bound used for a geometric tail. -/
theorem tail {s : ℕ → ℝ}
    (next : ∀ i, 2 * s (i+1) ≤ s i) (pos : ∀ i, 0 ≤ s i) (n : ℕ) :
    ∑ i ∈ Finset.range n, s i ≤ 2 * s 0 := by
  suffices h : ∑ i ∈ Finset.range n, s i + 2 * s n ≤ 2*s 0 by linarith [pos n]
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ]; linarith [next n]

/-- Each nonnegative Fourier coefficient contributes a nonnegative
difference from the potential at the origin, for the negative sign. -/
theorem nonnegative {w : ℝ} (hw : 0 ≤ w) (x : ℝ) :
    0 ≤ w*(1-Real.cos x) := mul_nonneg hw (sub_nonneg.mpr (Real.cos_le_one x))

/-- Bound the diagonal part of the readout without dividing by an
unknown mass scale. All frequencies are positive. -/
theorem twist {a b c p q u v : ℝ} (unit : u^2+v^2=1)
    (ha : a=p*u^2+q*v^2) (hb : b=(p-q)*u*v) (hc : c=p*v^2+q*u^2)
    (hp : 0 < p) (hq : p ≤ q) :
    |2*u*v| * (q/p) * |a-c| * (a*c-b^2) ≤ 2*|b| *(a+c)^2 := by
  have hh := (ShieldLaw.rotation unit ha hb hc).1
  have h : a*c-b^2=p*q := by
    rw [ha,hb,hc]
    linear_combination p*q*(u^2+v^2+1)*unit
  have H : a+c=p+q := by rw [ha,hc]; linear_combination (p+q)*unit
  have hj : |a-c| ≤ |p-q| := by
    rw [← sq_le_sq]; nlinarith [sq_nonneg b]
  calc
    _ = |2*u*v| * |a-c| * q^2 := by rw [h]; field_simp
    _ ≤ |2*u*v| * |p-q| * (a+c)^2 := by
      rw [H]; gcongr <;> linarith
    _ = _ := by rw [hb,← abs_mul,show 2*u*v*(p-q) = 2*((p-q)*u*v) by ring,abs_mul,abs_of_pos
      (show (0:ℝ)<2 by norm_num)]

namespace Check

/-- Exact arithmetic on the supplied Taylor tables, evaluated in the kernel. -/
structure I where
  lo : ℚ
  hi : ℚ
  deriving DecidableEq

def I.add (a b : I) : I := ⟨a.lo+b.lo,a.hi+b.hi⟩
def I.sub (a b : I) : I := ⟨a.lo-b.hi,a.hi-b.lo⟩
def I.mul (a b : I) : I :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩
def I.abs (a : I) : I :=
  ⟨if a.lo*a.hi > 0 then min |a.lo| |a.hi| else 0, max |a.lo| |a.hi|⟩
def I.pow (a : I) (k : ℕ) : I := ⟨a.lo^k,a.hi^k⟩
def I.scale (a : I) (w : ℚ) : I := ⟨min (w*a.lo) (w*a.hi),max (w*a.lo) (w*a.hi)⟩

structure Term where
  p : ℕ
  q : ℕ
  a : ℤ
  b : ℤ
  c : ℤ

structure Model where
  first : ℕ
  omitted : ℕ
  t : ℚ
  x : I
  pos : Bool
  terms : List Term

def Model.entry (m : Model) (h : ℕ) (f : Term → ℤ) : I :=
  let n := m.omitted
  let e := 2*(4:ℚ)^n*n^2*m.first.factorial/(n.factorial:ℚ)*m.t^(n-m.first-h)
  m.terms.foldl (fun z r =>
    if f r == 0 then z else
    let k := r.p+r.q
    let j := if m.pos then r.p else r.q
    let c := (-1:ℚ)^(k-j)*(f r:ℚ)*m.first.factorial/(k.factorial:ℚ)
    z.add (((m.x.pow j).scale c).mul ((I.mk 0 m.t).pow (k-m.first-h)))
  ) ⟨-e,e⟩

def Model.body (m : Model) (i j k : ℕ) (a b c h gap : I) : Bool :=
  let t := I.mk 0 m.t
  let d := min (i+k) (2*j)
  decide (0 < m.t ∧ 8*m.t*(m.omitted+1:ℕ) ≤ (m.omitted:ℚ)^2 ∧
    0 < m.x.lo ∧ m.x.lo ≤ m.x.hi ∧ m.x.hi ≤ 1 ∧ m.first+2 ≤ m.omitted) &&
  m.terms.all (fun z =>
    decide (m.first ≤ z.p+z.q ∧ z.p+z.q < m.omitted ∧
      (z.a = 0 ∨ m.first+i ≤ z.p+z.q) ∧
      (z.b = 0 ∨ m.first+j ≤ z.p+z.q) ∧
      (z.c = 0 ∨ m.first+k ≤ z.p+z.q))) &&
  decide (m.entry i Term.a = a ∧ m.entry j Term.b = b ∧ m.entry k Term.c = c ∧
    h = ((a.mul c).mul (t.pow (i+k-d))).sub ((b.abs.pow 2).mul (t.pow (2*j-d))) ∧
    gap = ((a.mul (t.pow i)).sub (c.mul (t.pow k))).abs)

end Check

end VacuumLaw
