module

public import PhysicsCAS.RosenField

/-! Four-dimensional Brinkmann chart (u,v,x,y).
g = -2 du dv + dx² + dy² - (p(u)x²+q(u)y²)du².
No change of chart at conjugate points. Coordinate S denotes u. -/
@[expose] public section
noncomputable section
namespace Brinkmann
open Rosen (Axis sum4 wave radiation)
open Rosen.Axis
set_option maxHeartbeats 3000000

def metric (H : ℝ) : Axis → Axis → ℝ
  | S,S => -H
  | S,V | V,S => -1
  | X,X | Y,Y => 1
  | _,_ => 0

def inv (H : ℝ) : Axis → Axis → ℝ
  | V,V => H
  | S,V | V,S => -1
  | X,X | Y,Y => 1
  | _,_ => 0

theorem inverse (H : ℝ) (i j : Axis) :
    sum4 (fun k => metric H i k*inv H k j)=if i=j then 1 else 0 := by
  cases i <;> cases j <;> simp [sum4,metric,inv]

def D (i : Axis) (f : ℝ → ℝ → ℝ → ℝ) (u x y : ℝ) :=
  match i with
  | S => deriv (fun t => f t x y) u
  | V => 0
  | X => deriv (fun t => f u t y) x
  | Y => deriv (fun t => f u x t) y

def connection (a b c : ℝ) : Axis → Axis → Axis → ℝ
  | V,S,S => c
  | V,S,X | V,X,S | X,S,S => a
  | V,S,Y | V,Y,S | Y,S,S => b
  | _,_,_ => 0

theorem symmetric (a b c : ℝ) (i j k : Axis) :
    connection a b c i j k=connection a b c i k j := by
  cases i <;> cases j <;> cases k <;> rfl

def U (p q : ℝ → ℝ) (u x y : ℝ) := p u*x^2+q u*y^2
def tensor (p q : ℝ → ℝ) (u x y : ℝ) := metric (U p q u x y)
def gamma (p q : ℝ → ℝ) (u x y : ℝ) :=
  connection (p u*x) (q u*y) (U (deriv p) (deriv q) u x y/2)

def grad (a b c : ℝ) : Axis → ℝ
  | S => c
  | V => 0
  | X => a
  | Y => b

variable {p q : ℝ → ℝ}

theorem jet (hp : Differentiable ℝ p) (hq : Differentiable ℝ q)
    (u x y : ℝ) (i j k : Axis) :
    D i (fun t r s => tensor p q t r s j k) u x y =
      radiation (-2*grad (p u*x) (q u*y) (U (deriv p) (deriv q) u x y/2) i) j k := by
  have a := (((hp u).hasDerivAt.mul_const (x^2)).fun_add
    ((hq u).hasDerivAt.mul_const (y^2))).fun_neg.deriv
  cases i <;> cases j <;> cases k <;>
    simp only [D,tensor,metric,U,radiation,grad,a] <;> simp <;> ring

theorem identity (H a b c : ℝ) (i j k : Axis) :
    radiation (-2*grad a b c i) j k =
      sum4 fun l => connection a b c l i j*metric H l k+
        connection a b c l i k*metric H j l := by
  cases i <;> cases j <;> cases k <;>
    simp [radiation,grad,connection,sum4,metric] <;> ring

theorem compatible (hp : Differentiable ℝ p) (hq : Differentiable ℝ q)
    (u x y : ℝ) (i j k : Axis) :
    D i (fun t r s => tensor p q t r s j k) u x y =
      sum4 fun l => gamma p q u x y l i j*tensor p q u x y l k+
        gamma p q u x y l i k*tensor p q u x y j l := by
  rw [jet hp hq]
  exact identity _ _ _ _ _ _ _

/-- Curvature convention R^i_{jkl}. -/
def R (p q : ℝ → ℝ) (u x y : ℝ) (i j k l : Axis) :=
  let g := gamma p q u x y
  D k (fun t r s => gamma p q t r s i l j) u x y -
  D l (fun t r s => gamma p q t r s i k j) u x y +
  sum4 fun m => g i k m*g m l j-g i l m*g m k j

def ricci (p q : ℝ → ℝ) (u x y : ℝ) (i j : Axis) :=
  sum4 fun k => R p q u x y k i k j

theorem tide (p q : ℝ → ℝ) (u x y : ℝ) :
    R p q u x y X S X S=p u ∧ R p q u x y Y S Y S=q u := by
  simp [R,D,gamma,sum4,connection]

theorem trace (p q : ℝ → ℝ) (u x y : ℝ) (i j : Axis) :
    ricci p q u x y i j=radiation (p u+q u) i j := by
  cases i <;> cases j <;> simp [ricci,R,D,gamma,sum4,connection,radiation]

end Brinkmann
