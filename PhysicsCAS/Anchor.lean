module

public import PhysicsCAS.Reciprocity
public import Mathlib.Analysis.Calculus.MeanValue

/-! A signed estimate in one experiment limits drift-corrected rates in another. -/
@[expose] public section
noncomputable section
namespace AnchorLaw

def quad (a b d x y : ℝ) := a*x^2+2*b*x*y+d*y^2

theorem psd {a b d : ℝ} (h : 0 ≤ a+d) (k : 0 ≤ a*d-b^2) (x y : ℝ) :
    0 ≤ quad a b d x y := by
  have ha : 0 ≤ a := by
    by_contra! hn
    have hd : 0 < d := by linarith
    linarith [mul_neg_of_neg_of_pos hn hd, sq_nonneg b]
  unfold quad
  rcases ha.eq_or_lt with hh|hh
  · have hb : b = 0 := by nlinarith
    rw [← hh,hb]
    simp only [mul_zero,zero_mul,zero_add]
    exact mul_nonneg (by linarith) (sq_nonneg _)
  · apply nonneg_of_mul_nonneg_right _ hh
    linarith only [sq_nonneg (a*x+b*y),mul_nonneg k (sq_nonneg y)]

theorem eigenBounds {a b d c C : ℝ}
    (t : 2*c ≤ a+d) (t' : a+d ≤ 2*C)
    (k : 0 ≤ (a-c)*(d-c)-b^2) (k' : 0 ≤ (C-a)*(C-d)-b^2) (x y : ℝ) :
    c*(x^2+y^2) ≤ quad a b d x y ∧ quad a b d x y ≤ C*(x^2+y^2) := by
  have h := psd (a := a-c) (d := d-c) (by linarith) k x y
  have u := psd (a := C-a) (d := C-d) (by linarith) k' x (-y)
  unfold quad at *
  constructor <;> linarith only [h,u]

/-- The source and differential couplings on the two populated axes. -/
theorem active (x y s d : ℝ) :
    (x+s*y)*(d*y)+(y+s*x)*(d*x) = quad (s*d) d (s*d) x y := by
  unfold quad
  ring

/-- No combinatorial explosion in the number of dormant modes. -/
theorem repeated {ι : Type} [Fintype ι] (f : ι → ℝ) (z c C : ℝ)
    (empty : c ≤ z ∧ z ≤ C)
    (h : ∀ i, c ≤ z+Fintype.card ι*f i ∧ z+Fintype.card ι*f i ≤ C) :
    c ≤ z+∑ i, f i ∧ z+∑ i, f i ≤ C := by
  cases isEmpty_or_nonempty ι with
  | inl hi => simp [empty]
  | inr hi =>
    have hp : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have lo := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).1)
    have up := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).2)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum] at lo up
    constructor <;> apply le_of_mul_le_mul_left _ hp <;> linarith only [lo,up]

def length (x y : ℝ) := Real.sqrt (x^2 + y^2)

theorem length_sq (x y : ℝ) : length x y ^ 2 = x^2+y^2 := by
  exact Real.sq_sqrt (by positivity)

theorem length_nonneg (x y : ℝ) : 0 ≤ length x y := Real.sqrt_nonneg _

theorem triangle (x y u v : ℝ) :
    length (x+u) (y+v) ≤ length x y + length u v := by
  have cs : x*u+y*v ≤ length x y * length u v := by
    apply le_of_sq_le_sq _ (mul_nonneg (length_nonneg _ _) (length_nonneg _ _))
    rw [mul_pow,length_sq,length_sq]
    linarith only [sq_nonneg (x*v-y*u)]
  apply le_of_sq_le_sq _ (add_nonneg (length_nonneg _ _) (length_nonneg _ _))
  rw [add_sq,length_sq,length_sq,length_sq]
  linarith only [cs]

theorem mixed (x y u v : ℝ) :
    2*|x*y-u*v| ≤ (length x y + length u v) * length (x-u) (y-v) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (triangle x y u v) (length_nonneg _ _))
  apply le_of_sq_le_sq _ (mul_nonneg (length_nonneg _ _) (length_nonneg _ _))
  rw [mul_pow,mul_pow,sq_abs,length_sq,length_sq]
  linarith only [sq_nonneg ((x+u)*(x-u)-(y+v)*(y-v))]

theorem variation {a b d C : ℝ} (hc : 0 ≤ C)
    (det : 0 ≤ a*d-b^2)
    (bounds : ∀ x y, 0 ≤ quad a b d x y ∧ quad a b d x y ≤ C*(x^2+y^2))
    (x y u v : ℝ) :
    |quad a b d x y-quad a b d u v| ≤ C*(length x y+length u v)*length (x-u) (y-v) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (triangle x y u v) hc) (length_nonneg _ _))
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg hc (length_nonneg _ _)) (length_nonneg _ _))
  rw [mul_pow,mul_pow,sq_abs,length_sq,length_sq]
  have t := mul_le_mul (bounds (x+u) (y+v)).2 (bounds (x-u) (y-v)).2
    (bounds (x-u) (y-v)).1 (by positivity)
  unfold quad at *
  linarith only [t, mul_nonneg det (sq_nonneg ((x+u)*(y-v)-(x-u)*(y+v)))]

theorem mass {x y u v m W : ℝ}
    (hw : u^2+v^2+m^2*(x^2+y^2) ≤ W) :
    2*m*|x*v+y*u| ≤ W := by
  rcases le_total 0 (x*v+y*u) with h|h
  · rw [abs_of_nonneg h]
    linarith only [hw,sq_nonneg (u-m*y),sq_nonneg (v-m*x)]
  · rw [abs_of_nonpos h]
    linarith only [hw,sq_nonneg (u+m*y),sq_nonneg (v+m*x)]

theorem cs (a b x y : ℝ) : |a*x+b*y| ≤ length a b * length x y := by
  apply le_of_sq_le_sq _ (mul_nonneg (length_nonneg _ _) (length_nonneg _ _))
  rw [sq_abs,mul_pow,length_sq,length_sq]
  linarith only [sq_nonneg (a*y-b*x)]

def Speed (x y : ℝ → ℝ) (V : ℝ) : Prop :=
  ∀ s t, length (x s-x t) (y s-y t) ≤ V*|s-t|

/-- Project on the displacement. Independent coordinate bounds would cost √2. -/
theorem speed {x y u v : ℝ → ℝ} {V : ℝ} (hV : 0 ≤ V)
    (hx : ∀ t, HasDerivAt x (u t) t) (hy : ∀ t, HasDerivAt y (v t) t)
    (h : ∀ t, u t^2+v t^2 ≤ V^2) : Speed x y V := by
  intro s t
  let a := x s-x t
  let b := y s-y t
  have df : ∀ t, HasDerivAt (fun r => a*x r+b*y r) (a*u t+b*v t) t :=
    fun t => ((hx t).const_mul a).add ((hy t).const_mul b)
  have dh : ∀ t, |a*u t+b*v t| ≤ length a b * V := by
    intro r
    apply le_trans (cs _ _ _ _)
    apply mul_le_mul_of_nonneg_left _ (length_nonneg _ _)
    exact le_of_sq_le_sq (by rw [length_sq]; exact h r) hV
  have k := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun r _ => (df r).hasDerivWithinAt)
    (fun r _ => by rw [Real.norm_eq_abs]; exact dh r) (Set.mem_univ t) (Set.mem_univ s)
  simp only [Real.norm_eq_abs] at k
  have z : length a b ^ 2 ≤ length a b * V * |s-t| := by
    rw [length_sq]
    have eq : a^2 + b^2 = (a*x s+b*y s)-(a*x t+b*y t) := by dsimp [a,b]; ring
    exact le_trans eq.le (le_trans (le_abs_self _) k)
  rcases (length_nonneg a b).eq_or_lt with he|he
  · change length a b ≤ _
    rw [← he]
    positivity
  · exact le_of_mul_le_mul_left (by rw [← mul_assoc]; linarith only [z]) he

def Filter {ι : Type} [Fintype ι] (w t : ι → ℝ) (m l κ : ℝ) : Prop :=
  (∑ i, w i) = 1 ∧ (∑ i, |w i|) ≤ κ ∧ ∀ i, |m-t i| ≤ l

theorem weighted {ι : Type} [Fintype ι] {w z : ι → ℝ} {κ A h U : ℝ}
    (hw : (∑ i, w i) = 1) (hk : (∑ i, |w i|) ≤ κ)
    (hu : (∑ i, w i*z i) ≤ U) (hh : 0 ≤ h) (hz : ∀ i, |A-z i| ≤ h) :
    A ≤ U + κ*h := by
  have k := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    calc
      w i*(A-z i) ≤ |w i*(A-z i)| := le_abs_self _
      _ ≤ |w i| * h := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hz i) (abs_nonneg _))
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw] at k
  linarith only [hu,k,mul_le_mul_of_nonneg_right hk hh]

def Positive (a b d c C : ℝ) : Prop :=
  0 < c ∧ c ≤ C ∧ 0 ≤ a*d-b^2 ∧
    ∀ x y, c*(x^2+y^2) ≤ quad a b d x y ∧ quad a b d x y ≤ C*(x^2+y^2)

theorem filtered {ι : Type} [Fintype ι] {x y : ℝ → ℝ} {w t : ι → ℝ}
    {m l κ a b d c C U V : ℝ}
    (h : Positive a b d c C) (hv : 0 ≤ V) (sp : Speed x y V)
    (hl : 0 ≤ l) (hw : Filter w t m l κ)
    (hu : (∑ i, w i*quad a b d (x (t i)) (y (t i))) ≤ U) :
    let r := length (x m) (y m)
    c*r^2 ≤ U + κ*(C*(2*r+V*l)*(V*l)) := by
  intro r
  obtain ⟨hc,he,det,bounds⟩ := h
  obtain ⟨sw,aw,tw⟩ := hw
  have hi := hc.le.trans he
  have hr : 0 ≤ r := length_nonneg _ _
  have sq : c*r^2 ≤ quad a b d (x m) (y m) := by
    dsimp [r]
    rw [length_sq]
    exact (bounds _ _).1
  apply sq.trans
  apply weighted sw aw hu (by positivity)
  intro i
  have hg := (sp m (t i)).trans (mul_le_mul_of_nonneg_left (tw i) hv)
  have hd : length (x (t i)) (y (t i)) ≤ r + V*l := by
    have k := triangle (x m) (y m) (-(x m-x (t i))) (-(y m-y (t i)))
    simp only [neg_sub,add_sub_cancel] at k
    have u : length (x (t i)-x m) (y (t i)-y m) =
        length (x m-x (t i)) (y m-y (t i)) := by
      unfold length
      rw [sub_sq_comm (x (t i)),sub_sq_comm (y (t i))]
    rw [u] at k
    exact k.trans (add_le_add_right hg _)
  have all : ∀ u v, 0 ≤ quad a b d u v ∧ quad a b d u v ≤ C*(u^2+v^2) :=
    fun u v => ⟨le_trans (by positivity) (bounds u v).1,(bounds u v).2⟩
  apply le_trans (variation hi det all _ _ _ _)
  apply mul_le_mul _ hg (length_nonneg _ _) (by positivity)
  apply mul_le_mul_of_nonneg_left _ hi
  change r + _ ≤ _
  linarith only [hd]

theorem radius {r c a k v U B : ℝ} (hc : 0 < c)
    (hk : 0 ≤ k) (hv : 0 ≤ v) (hb : 0 ≤ B)
    (bound : c*r^2 ≤ U+a*(2*r+v)*v) (obs : U ≤ c*B^2) (coef : a ≤ k*c) :
    r ≤ B + (2*k+1)*v := by
  by_contra! hh
  have hp : 0 < r := by linarith [mul_nonneg hk hv]
  have s := mul_lt_mul_of_pos_right hh (show 0 < r+B by positivity)
  have u : k*v ≤ r := by linarith [mul_nonneg hk hv]
  have h : k*(2*r+v)*v < r^2-B^2 := by
    linarith only [s, mul_le_mul_of_nonneg_right u hv, mul_nonneg hb hv,
      mul_nonneg hk (mul_nonneg hb hv)]
  linarith only [bound,obs,mul_lt_mul_of_pos_left h hc,
    mul_le_mul_of_nonneg_right coef (show 0 ≤ (2*r+v)*v by positivity)]

def Strip (f : ℝ → ℝ) (l r drift K : ℝ) : Prop :=
  ∀ s t, l ≤ s → t ≤ r → s < t → |f t-f s-drift*(t-s)| ≤ K*(t-s)

def readout (x y : ℝ → ℝ) (z drift e t : ℝ) :=
  z + drift*t + e*(x t*y t)

theorem strip {x y : ℝ → ℝ} {V m D B L e l r : ℝ}
    (sp : Speed x y V) (hV : 0 ≤ V)
    (he : |e| ≤ L) (hb : length (x m) (y m) ≤ B)
    (hl : m-l ≤ D) (hr : r-m ≤ D) (z drift : ℝ) :
    Strip (readout x y z drift e) l r drift (L*V*(B+V*D)) := by
  have localSize : ∀ u, l ≤ u → u ≤ r → length (x u) (y u) ≤ B+V*D := by
    intro u ha hh
    have h := triangle (x m) (y m) (x u-x m) (y u-y m)
    simp only [add_sub_cancel] at h
    apply h.trans
    exact add_le_add hb ((sp u m).trans (mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by linarith,by linarith⟩) hV))
  intro s t hs ht hst
  have ls := localSize s hs (hst.le.trans ht)
  have lt := localSize t (hs.trans hst.le) ht
  have w := sp t s
  rw [abs_of_pos (sub_pos.mpr hst)] at w
  have n := mul_le_mul (add_le_add lt ls) w (length_nonneg _ _)
    (add_nonneg ((length_nonneg _ _).trans lt) ((length_nonneg _ _).trans ls))
  have k := (mixed (x t) (y t) (x s) (y s)).trans n
  have id : readout x y z drift e t-readout x y z drift e s-drift*(t-s)
      = e*(x t*y t-x s*y s) := by unfold readout; ring
  rw [id,abs_mul]
  apply le_trans (mul_le_mul_of_nonneg_right he (abs_nonneg _))
  linarith only [mul_le_mul_of_nonneg_left k ((abs_nonneg _).trans he)]

/-- The clock averages may be represented by arbitrary times in their gates. -/
def Cut (f : ℝ → ℝ) (l r sign gap short long : ℝ) : Prop :=
  ∃ u v, l ≤ u ∧ v ≤ r ∧ short ≤ v-u ∧ v-u ≤ long ∧ gap ≤ sign*(f v-f u)

def Endpoint (gap short long s : ℝ) : Prop :=
  0 < short ∧ ((0 ≤ s ∧ s*long ≤ gap) ∨ (s ≤ 0 ∧ s*short ≤ gap))

theorem rate {f : ℝ → ℝ} {l r sign gap short long s drift K : ℝ}
    (h : Strip f l r drift K) (obs : Cut f l r sign gap short long)
    (ok : Endpoint gap short long s) (hs : sign = 1 ∨ sign = -1) :
    s ≤ K + sign*drift := by
  obtain ⟨u,v,hl,hr,h₁,h₂,hg⟩ := obs
  obtain ⟨h₀,ha⟩ := ok
  have hp := h₀.trans_le h₁
  have d : s*(v-u) ≤ gap := by
    rcases ha with ⟨ht,ha⟩|⟨ht,ha⟩
    · exact (mul_le_mul_of_nonneg_left h₂ ht).trans ha
    · exact (mul_le_mul_of_nonpos_left h₁ ht).trans ha
  have hv := abs_le.mp (h u v hl hr (sub_pos.mp hp))
  apply le_of_mul_le_mul_right _ hp
  rcases hs with e|e <;> rw [e] at hg ⊢ <;> linarith only [d,hg,hv.1,hv.2]

theorem exclude {K L V B T W : ℝ} (hk : K ≤ L*V*(B+V*T))
    (hL : 0 ≤ L) (ht : 0 ≤ T) (hw : V^2 ≤ W)
    (gap : L*T*W < K) (sq : L^2*B^2*W < (K-L*T*W)^2) : False := by
  have s : K-L*T*W ≤ L*V*B := by
    linarith only [hk, mul_le_mul_of_nonneg_left hw (mul_nonneg hL ht)]
  have a := pow_le_pow_left₀ (sub_nonneg.mpr gap.le) s 2
  linarith only [a,sq,mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ L^2*B^2)]

theorem required {K L V B T W : ℝ} (hk : K ≤ L*V*(B+V*T))
    (hp : 0 < K) (hL : 0 ≤ L) (ht : 0 ≤ T)
    (gap : L*T*W ≤ K) (sq : L^2*B^2*W ≤ (K-L*T*W)^2) : W ≤ V^2 := by
  by_contra! hw
  have s : K-L*T*W ≤ L*V*B := by
    linarith only [hk, mul_le_mul_of_nonneg_left hw.le (mul_nonneg hL ht)]
  have a := pow_le_pow_left₀ (sub_nonneg.mpr gap) s 2
  have h : 0 ≤ L^2*B^2 := by positivity
  rcases h.eq_or_lt with hzero | hpos
  · have zero : L*B = 0 := by
      apply sq_eq_zero_iff.mp
      rw [mul_pow,← hzero]
    have e : L*T*V^2 < L*T*W := by
      apply mul_lt_mul_of_pos_left hw
      by_contra! k
      linarith only [hp,hk,mul_le_mul_of_nonneg_right k (sq_nonneg V),
        congrArg (fun z => z*V) zero]
    linarith only [e,hk,gap,congrArg (fun z => z*V) zero]
  · linarith only [a,sq,mul_lt_mul_of_pos_left hw hpos]

/-- The processor need not be a convex average. It may have negative weights. -/
def Report (x y : ℝ → ℝ) (m l κ a b d U : ℝ) : Prop :=
  ∃ (n : ℕ) (w t : Fin n → ℝ), Filter w t m l κ ∧
    (∑ i, w i*quad a b d (x (t i)) (y (t i))) ≤ U

def Travel (lo hi m l κ c C U D k T : ℝ) : Prop :=
  0 ≤ U ∧ 0 ≤ l ∧ 0 ≤ k ∧ 0 ≤ T ∧ κ*C ≤ k*c ∧
    m-lo ≤ D ∧ hi-m ≤ D ∧ T = D+(2*k+1)*l

def Needs (f : ℝ → ℝ) (lo hi K : ℝ) : Prop :=
  ∀ drift rate, Strip f lo hi drift rate → K ≤ rate

theorem transfer {x y : ℝ → ℝ} {V lo hi m l κ a b d c C U D k T z drift e L K : ℝ}
    (h : Positive a b d c C) (hv : 0 ≤ V) (sp : Speed x y V) (he : |e| ≤ L)
    (data : Needs (readout x y z drift e) lo hi K)
    (sat : Report x y m l κ a b d U) (ok : Travel lo hi m l κ c C U D k T) :
    K ≤ L*V*(Real.sqrt (U/c)+V*T) := by
  obtain ⟨n,w,t,hw,hu⟩ := sat
  obtain ⟨hu₀,hl,hk,_,hc,hd,hD,ht⟩ := ok
  have hy := filtered h hv sp hl hw hu
  have hc₀ := h.1
  have sq : U ≤ c*(Real.sqrt (U/c))^2 := by
    rw [Real.sq_sqrt (by positivity)]
    exact le_of_eq (by field_simp)
  have r : length (x m) (y m) ≤ Real.sqrt (U/c) + (2*k+1)*(V*l) := by
    apply radius hc₀ hk (by positivity) (Real.sqrt_nonneg _) _ sq hc
    linarith only [hy]
  rw [ht]
  linarith only [data _ _ (strip sp hv he r hd hD z drift)]

theorem duration {x y u v : ℝ → ℝ} {lo hi z drift e L K m W : ℝ} (hm : 0 < m)
    (hx : ∀ t, HasDerivAt x (u t) t) (hy : ∀ t, HasDerivAt y (v t) t)
    (hw : ∀ t, u t^2+v t^2+m^2*(x t^2+y t^2) ≤ W)
    (he : |e| ≤ L) (data : Needs (readout x y z drift e) lo hi K) :
    2*m*K ≤ L*W := by
  have df : ∀ t, HasDerivAt (fun t => e*(x t*y t)) (e*(x t*v t+y t*u t)) t := by
    intro t
    convert ((hx t).mul (hy t)).const_mul e using 1
    ring
  have dh : ∀ t, |e*(x t*v t+y t*u t)| ≤ L*W/(2*m) := by
    intro t
    rw [abs_mul]
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_left (mass (hw t)) ((abs_nonneg _).trans he),
      mul_le_mul_of_nonneg_right he (show 0 ≤ 2*m * |x t*v t+y t*u t| by positivity)]
  have s : Strip (readout x y z drift e) lo hi drift (L*W/(2*m)) := by
    intro r t _ _ h
    have k := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun p _ => (df p).hasDerivWithinAt)
      (fun p _ => by rw [Real.norm_eq_abs]; exact dh p) (Set.mem_univ r) (Set.mem_univ t)
    simp only [Real.norm_eq_abs,abs_of_pos (sub_pos.mpr h)] at k
    have id : readout x y z drift e t-readout x y z drift e r-drift*(t-r)
        = e*(x t*y t)-e*(x r*y r) := by unfold readout; ring
    rwa [id]
  linarith only [(le_div_iff₀ (by positivity : 0 < 2*m)).mp (data _ _ s)]

theorem both {f : ℝ → ℝ} {l r drift K A B p q m n s t h : ℝ}
    (hf : Strip f l r drift K)
    (x : Cut f l r 1 A p q) (y : Cut f l r (-1) B m n)
    (ok : Endpoint A p q s ∧ Endpoint B m n t ∧ 2*h ≤ s+t) : h ≤ K := by
  linarith only [ok.2.2,rate hf x ok.1 (Or.inl rfl), rate hf y ok.2.1 (Or.inr rfl)]

def Test (lo hi m l κ c C U D k T K L W : ℝ) : Prop :=
  Travel lo hi m l κ c C U D k T ∧ 0 < K ∧ 0 ≤ L ∧ L*T*W ≤ K ∧
    L^2*(U/c)*W ≤ (K-L*T*W)^2

theorem measured {x y : ℝ → ℝ} {V lo hi m l κ a b d c C U D k T z drift e L K W : ℝ}
    (h : Positive a b d c C) (hv : 0 ≤ V) (sp : Speed x y V) (he : |e| ≤ L)
    (data : Needs (readout x y z drift e) lo hi K)
    (sat : Report x y m l κ a b d U) (ok : Test lo hi m l κ c C U D k T K L W) :
    W ≤ V^2 := by
  obtain ⟨ok,hp,hl,gap,sq⟩ := ok
  have hc := h.1
  have hu := ok.1
  apply required (transfer h hv sp he data sat ok) hp hl ok.2.2.2.1 gap
  rwa [Real.sq_sqrt (by positivity)]

theorem limited {x y : ℝ → ℝ} {V lo hi m l κ a b d c C U D k T z drift e L K W : ℝ}
    (h : Positive a b d c C) (hv : 0 ≤ V) (sp : Speed x y V) (he : |e| ≤ L)
    (data : Needs (readout x y z drift e) lo hi K)
    (sat : Report x y m l κ a b d U) (hw : V^2 ≤ W)
    (ok : Travel lo hi m l κ c C U D k T ∧ 0 ≤ L ∧ L*T*W < K ∧
      L^2*(U/c)*W < (K-L*T*W)^2) : False := by
  obtain ⟨ok,hl,gap,sq⟩ := ok
  have hc := h.1
  have hu := ok.1
  apply exclude (transfer h hv sp he data sat ok) hl ok.2.2.2.1 hw gap
  rwa [Real.sq_sqrt (by positivity)]

end AnchorLaw
