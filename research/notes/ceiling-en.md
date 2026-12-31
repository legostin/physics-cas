# An upper bound on positive local minima of the frontier potential

[Study 113 in Russian](../113-ceiling.md) · [Formal statement](../../examples/ceiling/edge.lean) · [Potential and fields](../../PhysicsCAS/LeadingFields.lean) · [Input and certificate](../../reports/ceiling/edge.json)

**Update.** [Study 114](ratio-en.md) proves the stronger bound $104V<\mathcal D$ for the same potential.

**Claim.** Let $V$ be the leading homogeneous potential of [De Luca, Silverstein and Torroba, eqs. (4.15)–(4.16)](https://arxiv.org/pdf/2612.30255v1#page=33), after eliminating the exact flux component. Let $\mathcal D$ be the absolute value of its Casimir contribution, including the same inverse volume as $V$. At every positive local minimum,

$$
9653 V < 100\mathcal D .
$$

This covers eleven fields and also the ten-field slice at fixed $b=0$, even when the wall mode is unstable. The periods must be positive. No flux quantisation, Hessian invertibility or small-shear expansion is required. The formal statement allows any fixed real tilt and nonnegative overall winding coefficient.

[O. Guleryuz, eq. (3.9) and appendix A.4](https://arxiv.org/pdf/2612.43543v1#page=10) obtains $48V\le\mathcal D$. The largest ratio in the census is reported to be at most $1/167$. The theorem improves the analytic estimate while leaving a gap to the numerical survey. Priority has not been established. The assumptions about the underlying compactification and the effects of corrections are outside the theorem.

## Reduction

Use $V=K_0 E$ and $\mathcal D=K_0 D$, with $K_0$ a positive constant divided by the seven-period volume. Write $\ell=\ell_B$, $x=d_x$, $y=d_y$, $w=d_w$, $L=\ell^2/4$, $g=(a-\ell)^2/4$, $A=a(\ell-a)/4$. Denote by $p,q,T$ the signed amplitudes in the three flux squares of (4.15), in order. Put $P=Lx^2+p^2/4$, $Q=Ly^2+q^2/4$, $C=T^2/4$, and let $H>0$ be the wall cost at $b=0$. The [wall condition](../../PhysicsCAS/FluxResponse.lean) gives $b=0$ at a positive eleven-field minimum. Then $E=g+Lw^2+H+P+Q+C-D$.

We use the identities of appendix A.4 along with the [scale test](../../PhysicsCAS/Dilation.lean) from Study 109,

$$
Q=H+P,\quad Z=C+7E-H=g+Lw^2,\quad
A=Q+C+E/2,\quad D=P+Q+2C+6E,\quad C\ge21E,\quad 3/4<a/\ell<1 .
$$

**Mixed curvature.** The exact restriction to three scales is

$$
iju^6\left[(aij-\ell)^2/4+Lw^2+Hi^2+
u(Pi^2+Qj^2-D)+u^2C(ij)^2\right].
$$

Along $\log(i,j,u)=t(v+1/4,v-1/4,1)$, [nonnegative second derivative](../../PhysicsCAS/ScaleCurvature.lean) gives $8Rv^2+4Kv+J/2\ge0$ for every $v$, where

$$
R=a^2/4+C-E>0,\quad K=P+Q+4C-6E,\quad J=4(C-21E)-2H+Q .
$$

Consequently $K^2\le RJ$ and $J\ge0$.

**A joint shear and scale test.** Take the first scale variation of appendix A.2, multiplying $L_f,L_w$ by $\mu^{-1}$ and every other period by $\mu^2$. Vary $w$ simultaneously by $\delta=\sigma(\mu^3-\mu^{-3})$ with $\sigma=\pm1$, $\mu\ge1$. Write a squared winding length as $r=N+s^2+t^2$ with $s=L_f(j_t-\tau j_s)+wL_wj_s$, $t=L_wj_s$. Its new value is $r'=\mu^4 N+[(s+\delta t)^2+t^2]/\mu^2$. Then

$$
\mu^4r-r'=(\mu^6-1)(s-\sigma t/\mu^3)^2/\mu^2,\qquad
\mu^8r'-r=(\mu^{12}-1)N+(\mu^6-1)(s+\sigma\mu^3t)^2 .
$$

The [full series converges](../../PhysicsCAS/LatticeSum.lean) by comparison with a product of five inverse squares. Thus $D/\mu^{22}\le D'\le \mu^{44}D$. With $S=Lw-\ell xp/4+\ell yq/4$ and $M=L(1+x^2+y^2)$, local minimality implies

$$
0\le\mu^{12}(E+D+2S\delta+M\delta^2)-D-\mu^{30}E
$$

near one from above. The expression on the right vanishes at one and has derivative $12D-18E+12\sigma S$ there. Using both signs, [we obtain](../../PhysicsCAS/WindingPressure.lean) $|Lw|\le F_*:=D-3E/2+(P+Q)/2$. This avoids differentiating the series.

**Eliminating the scale.** Since $3g\le A$, $F_*\ge A+g$ and $Lg=(A+g)^2$. Moreover $L-R\ge C-E\ge0$, so

$$
L(A^2+F_*^2-ZR)=(L-R)F_*^2-(C-E)Lg+R(F_*^2-(Lw)^2)\ge0 .
$$

It follows that $ZK^2-(A^2+F_*^2)J\le0$.

**Exact sign check.** Suppose $nE\ge D$. Set $z=C-21E$, $r=nE-D$, then $E=(H+2P+2z+r)/(n-48)$. The expression just bounded above becomes a [cubic form](../../PhysicsCAS/CeilingCore.lean) in four nonnegative variables $H,P,z,r$. Its sign is strictly positive away from the origin for $n=9653/100$. [Five rational cones suffice](../../examples/ceiling/edge.lean). Every leaf has twenty positive coefficients. Since $H>0$, this contradicts the necessary inequality.

The relaxation fails for $n=4827/50$ at $(13,0,7,0)$. This witness is an obstruction to this particular argument. It need not be a physical state. The choice of variations and reduction were made explicitly. The program searches for the cones and generates the proof of the inequality.

## Verification

From a [configured checkout](../../scripts/setup), run

~~~sh
uv run --locked python -m physics_cas ceiling --replay reports/ceiling/edge.json --verify
scripts/ceiling --replay
~~~

`Generated.constraints` contains **both** implications. It uses `Ceiling.fromSign` and `Ceiling.fromSlice`, which obtain the required variations from the definition of a local minimum. The [simpler factor 96 proof](../../PhysicsCAS/Ceiling.lean) is also part of the Lean library. The manual identification of the formal definitions with the source equations remains open to inspection.
