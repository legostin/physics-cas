# A two-constraint energy bound for the frontier potential

[Study 114](../114-ratio.md) · [Lean statement and proof](../../examples/ratio/demo.lean) · [Search transcript](../../reports/ratio/demo.json) · [Controls](../../reports/ratio/controls.json)

**Result.** At every positive local minimum of the leading potential of [De Luca, Silverstein and Torroba, (4.15)–(4.16)](https://arxiv.org/pdf/2612.30255v1#page=33), after eliminating the exact flux component,

$$
104V<\mathcal D ,
$$

where $\mathcal D$ is the magnitude of the negative Casimir contribution with the same inverse-volume prefactor as $V$. This holds for the eleven fields and separately for a minimum at fixed $b=0$ in the other ten fields. The second statement requires no stability in $b$. The periods are positive. The flux parameters and fixed tilt can be arbitrary real numbers. No nondegeneracy assumption is needed.

[Guleryuz, eq. (3.9)](https://arxiv.org/pdf/2612.43543v1#page=10) gives $48V\le\mathcal D$ and reports $V/\mathcal D\le1/167$ in a numerical census. Our [previous analytic estimate](ceiling-en.md) was $9653V<100\mathcal D$. We have not established priority. The argument below leaves the physical supremum unknown and does not address corrections or the existence of the compactification.

## From a minimum to two cubics

Use [the same notation and mixed curvature test as before](ceiling-en.md). Suppress the positive volume prefactor, so that $\mathcal D/V=D/E$. At the positive minimum $b=0$. Write $x,y,w$ for the three shears and $p,q,T$ for the signed flux amplitudes in (4.15). Put $L=\ell^2/4$, $g=(a-\ell)^2/4$, $A=a(\ell-a)/4$, $P=Lx^2+p^2/4$, $Q=Ly^2+q^2/4$, $C=T^2/4$, $N=P+Q$. The necessary conditions used below are

$$
Q=H+P,\quad Z:=C+7E-H=g+Lw^2,\quad A=Q+C+E/2,\quad
D=N+2C+6E,\quad C\ge21E,\quad 3/4<a/\ell<1 .
$$

[Mixed curvature](../../PhysicsCAS/ScaleCurvature.lean) yields $K^2\le RJ$, where $K=N+4C-6E$, $R=a^2/4+C-E$, $J=4(C-21E)-2H+Q$. All three are strictly positive.

**Plane contraction.** For a real parameter $k$ and small $t\ge0$ set

$$
f=(1-t)/(1+t),\quad d=(1-k^2t)/(1+k^2t),\quad h=4kt/((1+t)(1+k^2t)).
$$

Replace $(F,W,w)$ by $(fF,dW,(fw+h)/d)$. The winding components $m=F(j_t-\tau j_s)+wWj_s$, $s=Wj_s$ become $fm+hs,ds$. The squared length drops by

$$
4t\big((1+k^2t)m-k(1-t)s\big)^2/((1+t)^2(1+k^2t)^2) .
$$

Thus $D_t\ge D$ by [termwise comparison](../../PhysicsCAS/PlaneContraction.lean) of [convergent sums](../../PhysicsCAS/LatticeSum.lean). The local minimum gives $E_t\ge fd E$. The [quantity](../../PhysicsCAS/PlaneEnergy.lean) $(fd)^2(E_t+D_t-D-fdE)$ is nonnegative, vanishes at zero and involves no varying winding sum. Its [right derivative](../../PhysicsCAS/PlanePressure.lean) divided by four is

$$
I_0-Y_s+2kS+k^2(J_0-X_s)\ge0,
$$

where $X_s=L(x^2+y^2)$, $Y_s=(p^2+q^2)/4$, $S=Lw-\ell xp/4+\ell yq/4$, $I_0=g+2A+C+E/2+N$ and $J_0=Lw^2+N+E/2$.

**Two bounds.** Add $[(p+k\ell x)^2+(q-k\ell y)^2]/4$ and minimise in $k$ to obtain $(Lw)^2\le I_0J_0$. Minimising before adding gives $S^2\le(I_0-Y_s)(J_0-X_s)\le(I_0-Y_s)J_0$. The [stationary shear equations](../../PhysicsCAS/PlaneSlice.lean) are $\ell x=wp+Ty$, $\ell y=-wq+Tx$. Since $C\le L/4$ and $N\le L/2$, squaring gives $X_s\le4w^2Y_s\le2Z$. Cauchy then gives $(Lw-S)^2\le X_sY_s\le4w^2Y_s^2$. Consequently

$$
(Lw)^2\le S^2+4Lw^2Y_s\le I_0J_0-N^2+6ZN ,
$$

using $Y_sJ_0\ge(N-2Z)N$. Define

$$
U_* = A^2+(2A+C+E/2+N)(Z+N+E/2)-(2Q+C+2E)Z .
$$

The [identity](../../PhysicsCAS/PlaneBudget.lean) $U_*-ZR=I_0J_0-(Lw)^2+gC$, together with $gC>0$ and $K^2\le RJ$, yields [both strict constraints](../../PhysicsCAS/PlaneStress.lean)

$$
F_1=ZK^2-U_*J<0,\qquad F_2=F_1+(N^2-6ZN)J<0 .
$$

## Exact optimisation and its scope

Let $z=C-21E$. The two cubics are now functions of $H,P,z\ge0$ and $E>0$. Suppose $104E\ge D$. Set $r=104E-D$, so $E=(H+2P+2z+r)/56$. These substitutions cover the entire orthant for $i,j,k,r\ge0$.

| $(H,P,z)$ | Polynomial with nonnegative coefficients |
| --- | --- |
| $(i+4k,j,k)$ | $F_1$ |
| $(4i,j+k,i+k)$ | $F_1$ |
| $(4i,j,i+j+k)$ | $F_1+2F_2$ |

Each row contradicts the two strict inequalities. The program found the factor 104 by searching a grid from 60 to 160 at spacing $1/10$. It also found the subdivision, weights and following path for $t>0$.

$$
(H,P,z,E)=(4(1+t),0,1+t,3/28),\quad F_1=F_2=-3t(112t+229)^2/196,\quad D/E=104+56t.
$$

Hence **104 is the exact infimum for the two strict cubics**. This path has $Z=-3t$, $J=0$ and is [excluded by stationarity](../../PhysicsCAS/Ratio.lean). A different sequence of physical minima might or might not approach this value. The trial deformation and choice of constraints were supplied explicitly. Only the subsequent optimisation and generation of the arithmetic proof were automated.

## Verification

From a [configured checkout](../../scripts/setup) run

~~~sh
uv run --locked python -m physics_cas ratio --replay reports/ratio/demo.json --verify
scripts/ratio --replay
~~~

In [the generated file](../../examples/ratio/demo.lean), `Generated.physical` starts from the definition of the local minimum and `Generated.sharp` only concerns `Ratio.Holds`. The formal definitions of the [potential](../../PhysicsCAS/LeadingFields.lean) and [coordinates](../../PhysicsCAS/ScaleOrbit.lean) should be compared with the original equations when assessing the result.
