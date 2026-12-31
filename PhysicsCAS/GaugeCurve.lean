module

public import PhysicsCAS.Ratio

/-! The gauge deficit is bounded by a rational function of four costs.
The fixed-energy optimisation and a second cap will be supplied separately. -/
@[expose] public section
noncomputable section
namespace GaugeCurve
open ScaleOrbit Dilation CeilingBudget ScaleCurvature FluxBalance
set_option maxHeartbeats 2600000

def total (h p z e : ℝ) := h+2*p+2*z+48*e
def amp (h p z e : ℝ) := h+p+z+43*e/2
def slope (h p z : ℝ) := 4*z-h+p
def top (h p z e : ℝ) := amp h p z e * slope h p z
def bot (h p z e : ℝ) :=
  (h+2*p+4*z+78*e)^2-(z+20*e)*slope h p z

def head (d e : ℝ) := (d-5*e)*(d-48*e)
def base (d e : ℝ) := 3*d^2-16*d*e-60*e^2
def cap (r : ℝ) := head 1 r / base 1 r

def Edge : Prop := ∀ h p z e : ℝ, 0<h → 0≤p → 0≤z → 0<e →
  top h p z e * base (total h p z e) e < bot h p z e * head (total h p z e) e

def Price (c : ℝ) : Prop := ∀ h p z e : ℝ, 0≤h → 0≤p → 0≤z → 0<e →
  PlaneLimit.cubic h p z e < 0 → Ratio.secondCost h p z e < 0 →
  slope h p z + 3*p < 2*c*(total h p z e-104*e)

theorem basePos {d e : ℝ} (he : 0<e) (hd : 48*e≤d) : 0<base d e := by
  have q := sub_nonneg.mpr hd
  rw [show base d e = 3*(d-48*e)^2+272*(d-48*e)*e+6084*e^2 by unfold base; ring]
  positivity

theorem normalize {d e : ℝ} (hd : 0<d) :
    cap (e/d) = head d e / base d e := by
  have a : head 1 (e/d) = head d e / d^2 := by unfold head; field_simp
  have b : base 1 (e/d) = base d e / d^2 := by unfold base; field_simp
  rw [cap,a,b,div_div_div_cancel_right₀ (by positivity : d^2≠0)]

theorem allowance {h p z e : ℝ} (hh : 0<h) (hp : 0≤p) (hz : 0≤z) (he : 0<e)
    (hZ : 0≤z+28*e-h) : 2*amp h p z e * total h p z e < bot h p z e := by
  have i : bot h p z e-2*amp h p z e * total h p z e =
      (h+2*p)*(z+28*e-h)+4020*e^2+9*e*h+54*e*p+362*e*z+2*h*z+5*p*z+8*z^2 := by
    unfold bot amp slope total
    ring
  exact sub_pos.mp (i.symm ▸ (by positivity : 0 <
    (h+2*p)*(z+28*e-h)+4020*e^2+9*e*h+54*e*p+362*e*z+2*h*z+5*p*z+8*z^2))

def deficit (t : Terms) := (t.l-t.a)/t.a

variable {t : Terms}

theorem estimate (hd : Domain t) (hm : OrbitMin t) (hb : t.B=0) (he : 0<t.energy) :
    0<deficit t ∧
    deficit t * bot t.H t.P (t.C-21*t.energy) t.energy ≤ top t.H t.P (t.C-21*t.energy) t.energy := by
  have hl := (div_lt_one hd.2.1).mp (critical hd (stationary hm)).2
  have ha := hd.1
  have hx : 0<deficit t := div_pos (sub_pos.mpr hl) ha
  have hR : 0<R t := by unfold R; linarith [radialCost hm,sq_nonneg t.a]
  have hc := mul_le_mul_of_nonneg_left (restriction hm hb hR) hx.le
  have eq : deficit t * (t.a^2/4) = A t := by unfold deficit A; field_simp
  obtain ⟨q,_,a,_⟩ := identities (stationary hm) hb
  have k : t.H+2*t.P+4*(t.C-21*t.energy)+78*t.energy=K t := by unfold K; linarith
  have j : slope t.H t.P (t.C-21*t.energy)=ScaleCurvature.cost t := by unfold slope ScaleCurvature.cost; linarith
  have f : amp t.H t.P (t.C-21*t.energy) t.energy=A t := by unfold amp A; linarith
  refine ⟨hx,?_⟩
  rw [top,bot,j,f,k,show t.C-21*t.energy+20*t.energy=t.C-t.energy by ring]
  rw [R] at hc
  linear_combination hc + ScaleCurvature.cost t * eq

end GaugeCurve
