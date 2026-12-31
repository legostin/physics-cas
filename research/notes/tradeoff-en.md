# Vacuum energy and the normalised wall coupling

[Study 115](../115-tradeoff.md) · [Statement](../../PhysicsCAS/Tradeoff.lean) · [Proof](../../examples/tradeoff/demo.lean) · [Search](../../reports/tradeoff/demo.json)

Consider a positive local minimum of the leading homogeneous potential of [De Luca, Silverstein and Torroba, (4.15)–(4.16)](https://arxiv.org/pdf/2612.30255v1#page=33) after eliminating the exact flux component. The result also applies on the ten-field slice with $b=0$, regardless of stability in the eleventh direction. The periods must be positive. The flux parameters and fixed tilt may be real, the coefficient of the convergent winding sum may be nonnegative. No invertibility assumption is needed.

With $V$ the energy and $\mathcal D$ the magnitude of its Casimir contribution, write

$$
r=V/\mathcal D,\quad \Pi=U^2 V_0^2 F^3 W Z_0,\quad
s=g_4^2\Pi/(2\pi)^{10},\quad M=M_4\ell_{11}.
$$

Lengths are in eleven-dimensional Planck units. Use the unwarped kinetic normalisation of [Study 109](../109-dilation.md), for a constant unbroken generator at fixed trace. For the seven periods $X,Y,U,V_0,F,W,Z_0$ the wall coupling and mass scale are

$$
g_4^2=\frac{8(2\pi)^7}{XYUV_0FW},\qquad M^2=\frac{XYUV_0FWZ_0}{8(2\pi)^8}.
$$

**Result.** In addition to [the bound $0<r<1/104$](ratio-en.md),

$$
12+143r<s<16,\qquad s M^2=\frac{Z_0\Pi}{(2\pi)^{11}},\qquad
r\ge1/190\quad\Longrightarrow\quad s>64/5 .
$$

The identity follows from the normalisation. The energy-dependent inequalities follow from the stationary and stability conditions. More precisely, with $x=16/s-1$ and $y=P/D$ as defined below,

$$
0<x<\frac{(1-5r)(1-48r)}{3-16r-60r^2},\qquad
2x+3y<24(1-104r),\quad y\ge0.
$$

Any physical sequence approaching $r=1/104$ would require $s\to16$ and $P/D\to0$. The existence of such a sequence remains open.

## Derivation

Use the [two cubic constraints](ratio-en.md) and their notation except for $x,y$. Let $h=H>0$, $p=P\ge0$, $z=C-21E\ge0$, $e=E>0$. Then

$$
D=h+2p+2z+48e,\quad r=e/D,\quad A=a(\ell-a)/4=h+p+z+43e/2,\quad Z=z+28e-h>0 .
$$

Here $a=4F/(XY)$, $\ell=8(2\pi)^3/(UV_0 F Z_0)$, so $s=16a/\ell$, $x a^2/4=A$. Set $J=4z-h+p$, $K=h+2p+4z+78e$. Mixed curvature gives $K^2\le(a^2/4+z+20e)J$, hence

$$
x B\le AJ,\qquad B=K^2-(z+20e)J .
$$

The coefficients of $B$ are nonnegative with positive pure squares. At fixed $D,e$ the maximum of $AJ/B$ over the nonnegative orthant is at $h=p=0$, $2z=D-48e$. Indeed, expanding

$$
B(D-5e)(D-48e)-AJ(3D^2-16De-60e^2)
$$

after substitution for $D$ gives nonnegative coefficients including $4h^4$. The expression vanishes at that vertex. Since $h>0$ physically, the corresponding upper bound for $x$ is strict. The program [found the vertex and checked the signs](../../examples/tradeoff/demo.lean). Clearing the positive denominator in the comparison with $12+143r$ leaves $39r^2(173-660r)>0$.

For the second bound, the identity

$$
B-2AD=(h+2p)Z+4020e^2+9eh+54ep+362ez+2hz+5pz+8z^2
$$

gives $2xD<J$. We then search for a positive integer $c$ such that $J+3p<2c(D-104e)$ under the two cubic constraints alone. This is the linear ratio test

$$
112ce<(2c+1)h+(4c-4)(p+z).
$$

The [search](../../physics_cas/tradeoff_margin.py) gives $c=12$ with six cones. The witness $(h,p,z,e)=(3,0,1,109/1232)$ rules out every $c\le11$ for that intermediate problem. The coefficient of $p$ in the intermediate target is a choice. The proof makes no claim that the bounds are sharp on physical solutions.

## Numerical comparison and scope

Applying the inequalities to the rounded fields in the [two tables of Guleryuz's v1.0.0 census](https://github.com/GuleryuzOmer/frontier-ds-four-questions/tree/80f0df3b606fdd07e9d58bbf076a38b82a74aac6/python/results) gives $14.73246<s<15.99285$ across 18,379 records. The highest tabulated $r$ and the highest calculated $s$ occur at the same flux labels $(89,1,67526)$ with tilt $5/6$. The [numerical comparison](../../reports/tradeoff/census.json) does not certify the fields. The physical theorem is independent of those data. [The paper, section 3.5](https://arxiv.org/pdf/2612.43543v1#page=10) discusses an unstable wall direction for some of the ten-field minima and short periods on additional branches.

The choice of physical definitions and reduction to algebraic inequalities was explicit. The search for the optimal allocation, the integer coefficient and the arithmetic proofs was automatic. The normalisations and their correspondence with the original action need independent physical review. Priority has not been established. The result constrains joint values within the given potential. It does not determine a gauge coupling from a gravitational scale without the geometry, account for corrections, or establish unification.

From a [configured checkout](../../scripts/setup),

~~~sh
uv run --locked python -m physics_cas tradeoff --replay reports/tradeoff/demo.json --verify
scripts/tradeoff --replay
~~~

The generated theorem `Generated.physical` applies to the original potentials. `Generated.attained` concerns the rational relaxation. The [Russian paper](../115-tradeoff.md) gives the additional commands for independently comparing the CSV files and verifying their checksums.
