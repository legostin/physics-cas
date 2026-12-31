module

public import PhysicsCAS.FluxMinimum
public import PhysicsCAS.MonotoneBranch
public import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Differentiate only the explicit dependence on fluxes when following
a differentiable stationary branch. The positive normalization (including
inverse volume) can be any function of the adjusted fields. -/
@[expose] public section
noncomputable section
namespace FluxPath
open FluxBalance ScaleOrbit Set
set_option maxHeartbeats 2200000

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem envelope {f : ℝ × A → ℝ} {y : ℝ → A} {t d : ℝ}
    (hf : DifferentiableAt ℝ f (t,y t)) (hy : DifferentiableAt ℝ y t)
    (hs : HasFDerivAt (fun a => f (t,a)) (0 : A →L[ℝ] ℝ) (y t))
    (hd : HasDerivAt (fun u => f (u,y t)) d t) :
    HasDerivAt (fun u => f (u,y u)) d t := by
  have ht := hasDerivAt_id' t
  have h₁ := hf.hasFDerivAt.comp_hasDerivAt t (ht.prodMk (hasDerivAt_const t (y t)))
  have h₂ := hf.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t t).prodMk hy.hasDerivAt)
  have e₁ : fderiv ℝ f (t,y t) (1,0) = d := h₁.unique hd
  have e₂ : fderiv ℝ f (t,y t) (0,deriv y t) = 0 :=
    h₂.unique (hs.comp_hasDerivAt t hy.hasDerivAt)
  have eq : (1,deriv y t) = ((1:ℝ),(0:A)) + (0,deriv y t) := by simp
  have h := hf.hasFDerivAt.comp_hasDerivAt t (ht.prodMk hy.hasDerivAt)
  rw [eq,map_add,e₁,e₂,add_zero] at h
  exact h

def vary (s : State) (t G : ℝ) : State := {s with u:=s.u/t, v:=s.v*t, G:=G}
def path (p : Point) (t G : ℝ) : Point := {p with n:=p.n/t, m:=p.m*t, G:=G}

theorem physical (p : Point) (t G : ℝ) (hf : 0<p.F) :
    (vary (ofPoint p) t G).E = (path p t G).inner := by
  have e : vary (ofPoint p) t G = ofPoint (path p t G) := by
    simp only [vary,ofPoint,path,Point.data,State.mk.injEq,and_true,true_and]
    constructor <;> ring
  exact e ▸ FluxBalance.recover _ hf

def slope (s : State) (t G dG : ℝ) :=
  let z := vary s t G
  ((-s.u/t^2)*z.p+s.v*z.q+s.k*dG*z.T)/2

theorem partialSlope (s : State) {g : ℝ → ℝ} {t dg : ℝ}
    (ht : 0<t) (hg : HasDerivAt g dg t) :
    HasDerivAt (fun u => (vary s u (g u)).E) (slope s t (g t) dg) t := by
  have d := hasDerivAt_id' t
  have p := ((((hasDerivAt_const t s.u).fun_div d ht.ne').sub_const
    (s.l*s.w*s.x)).fun_pow 2)
  have q := (((d.const_mul s.v).add_const (s.l*s.w*s.y)).fun_pow 2)
  have r := ((((hg.add_const (16*s.b^2)).const_mul s.k).sub_const
    (s.l*s.x*s.y)).fun_pow 2)
  have h := ((((p.add q).add r).div_const 4).add_const
    (s.E - (s.p^2+s.q^2+s.T^2)/4))
  convert h using 1
  · funext u
    simp only [State.E,State.terms,Terms.energy,Terms.orbit,vary,State.p,State.q,State.T,Pi.add_apply]
    ring
  · simp only [slope,vary,State.p,State.q,State.T]
    ring

def family (s : A → State) (K : A → ℝ) (g : ℝ → ℝ) (p : ℝ × A) :=
  K p.2 * (vary (s p.2) p.1 (g p.1)).E
def onPath (s : A → State) (K : A → ℝ) (g : ℝ → ℝ) (y : ℝ → A) (t : ℝ) :=
  family s K g (t,y t)
def here (s : A → State) (g : ℝ → ℝ) (y : ℝ → A) (t : ℝ) :=
  vary (s (y t)) t (g t)

structure Regular (s : A → State) (K : A → ℝ) (g : ℝ → ℝ) (y : ℝ → A) (t : ℝ) : Prop where
  pos : 0 < K (y t)
  valid : Valid (here s g y t)
  fixed : Fixed (here s g y t)
  smooth : DifferentiableAt ℝ (family s K g) (t,y t)
  branch : DifferentiableAt ℝ y t
  rest : HasFDerivAt (fun a => family s K g (t,a)) (0 : A →L[ℝ] ℝ) (y t)

variable {s : A → State} {K : A → ℝ} {g : ℝ → ℝ} {y : ℝ → A} {t dg : ℝ}

theorem response (ht : 0<t) (h : Regular s K g y t) (hg : HasDerivAt g dg t) :
    HasDerivAt (onPath s K g y)
      (K (y t)*(2*(here s g y t).H + t*dg*(here s g y t).k*(here s g y t).T/2)/t) t := by
  apply envelope h.smooth h.branch h.rest
  have e := split (balanced h.valid h.fixed)
  have e' : t*slope (s (y t)) t (g t) dg =
      2*(here s g y t).H + t*dg*(here s g y t).k*(here s g y t).T/2 := by
    simp only [State.drift,State.pressure,here,slope,vary] at e ⊢
    simp only [State.p,State.q,State.T] at e ⊢
    field_simp at e ⊢
    linarith
  rw [←e',show K (y t)*(t*slope (s (y t)) t (g t) dg)/t =
    K (y t)*slope (s (y t)) t (g t) dg from by field_simp]
  exact (partialSlope (s (y t)) ht hg).const_mul (K (y t))

end FluxPath
