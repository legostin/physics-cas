module

public import PhysicsCAS.CeilingCore

/-! The leading potential as a function of the eleven independent fields.
The three fluxes and the list of modes are fixed here. -/
@[expose] public section
noncomputable section
namespace LeadingFields
open ScaleOrbit FluxBalance WindingTrial Filter Topology Real
set_option maxHeartbeats 2200000

abbrev Fields := (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ × ℝ)

def coords (v : Point) : Fields :=
  ((v.X,v.Y,v.U),(v.V,v.F,v.W,v.Z),(v.dx,v.dy,v.dw,v.b))

def make (n m G d : ℝ) (x : Fields) : Point :=
  ⟨x.1.1,x.1.2.1,x.1.2.2,x.2.1.1,x.2.1.2.1,x.2.1.2.2.1,x.2.1.2.2.2,
    x.2.2.1,x.2.2.2.1,x.2.2.2.2.1,x.2.2.2.2.2,n,m,G,d⟩

def Periods (v : Point) := 0<v.X ∧ 0<v.Y ∧ 0<v.U ∧ 0<v.V ∧ 0<v.F ∧ 0<v.W ∧ 0<v.Z

variable {ι : Type*}

def potential (f : ι → Mode) (c n m G : ℝ) (x : Fields) :=
  let v := make n m G 0 x
  (make n m G (c*sumAt f v) x).inner / v.volume

def Minimum (f : ι → Mode) (c : ℝ) (v : Point) :=
  IsLocalMin (potential f c v.n v.m v.G) (coords v)

def Slice (f : ι → Mode) (c : ℝ) (v : Point) :=
  IsLocalMinOn (potential f c v.n v.m v.G) {x | x.2.2.2.2.2=v.b} (coords v)

variable {f : ι → Mode} {c : ℝ} {v : Point}

theorem vol (h : Periods v) : 0 < v.volume := by
  obtain ⟨hx,hy,hu,hv,hf,hw,hz⟩ := h
  unfold Point.volume
  positivity

theorem value (hd : v.D = c*sumAt f v) :
    potential f c v.n v.m v.G (coords v) = v.inner/v.volume := by
  change ({v with D:=c*sumAt f v} : Point).inner/v.volume = _
  rw [←hd]

theorem pull {α : Type*} [TopologicalSpace α] {a : α} (p : α → Point)
    {S : Set Fields} (hd : v.D = c*sumAt f v)
    (hm : IsLocalMinOn (potential f c v.n v.m v.G) S (coords v)) (hs : ∀ t, coords (p t) ∈ S)
    (he : coords (p a)=coords v) (hp : ContinuousAt (fun t => coords (p t)) a)
    (flux : ∀ t, (p t).n=v.n ∧ (p t).m=v.m ∧ (p t).G=v.G) :
    ∀ᶠ t in 𝓝 a, v.inner/v.volume ≤
      ({p t with D:=c*sumAt f (p t)} : Point).inner / (p t).volume := by
  have ht := hp.tendsto
  rw [he] at ht
  have ht' := tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall hs⟩
  filter_upwards [ht'.eventually hm] with t h
  rw [value hd,←(flux t).1,←(flux t).2.1,←(flux t).2.2] at h
  exact h

theorem shearTest (h : Periods v) (hd : v.D=c*sumAt f v) (hm : Minimum f c v) :
    IsLocalMin (fun x : ℝ × ℝ × ℝ =>
      ({ofPoint v with x:=x.1,y:=x.2.1,b:=x.2.2} : State).E) (v.dx,v.dy,v.b) := by
  let p := fun x : ℝ × ℝ × ℝ => ({v with dx:=x.1,dy:=x.2.1,b:=x.2.2} : Point)
  have hf := h.2.2.2.2.1
  have t := pull (a:=(v.dx,v.dy,v.b)) p hd (IsLocalMin.isLocalMinOn hm Set.univ) (fun _ => trivial) rfl
    (by simp only [coords,p]; fun_prop) (fun _ => ⟨rfl,rfl,rfl⟩)
  filter_upwards [t] with x hx
  have eq : c*sumAt f (p x)=v.D := hd.symm
  rw [eq] at hx
  change v.inner/v.volume ≤ (p x).inner/v.volume at hx
  change (ofPoint v).E ≤ (ofPoint (p x)).E
  rw [FluxBalance.recover v hf,FluxBalance.recover (p x) hf]
  exact (div_le_div_iff_of_pos_right (vol h)).mp hx

theorem scales (f : ι → Mode) (v : Point) (i j s : ℝ) :
    sumAt f (v.scale i j s) = sumAt f v/s^22 := by
  have e (m : Mode) : (block (v.scale i j s) m).r =
      (s^2)^2*(block v m).r := by
    simp only [Point.scale,block,Block.r]
    ring
  have eq (m : Mode) : weight (block (v.scale i j s) m).r =
      weight (block v m).r / s^22 := by
    rw [e,weight,weight,sqrt_mul (sq_nonneg _),sqrt_sq (sq_nonneg _),mul_pow,
      ←pow_mul,div_div,mul_comm]
  simp only [sumAt,total,Function.comp_apply,eq,tsum_div_const]

end LeadingFields
