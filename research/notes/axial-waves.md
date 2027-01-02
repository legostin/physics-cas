# An axial background needs a third Maxwell square

[Main theorem](../../PhysicsCAS/AxialWaves.lean) · [Arbitrary scalar obstruction](../../PhysicsCAS/Axial.lean) · [Independent scalar model](independent-scalars.md) · [Automated compatibility test](../../docs/trace.md) · [Receipts](../../reports/axial/)

**Question.** Can transverse variation hidden in the constituent fields absorb a constant axial spin-two background when two travelling profiles vary independently?

**Answer for free scalar waves.** No. An axial signal with a nonzero background needs exactly three Maxwell squares. Without that background it needs exactly two and both Maxwell fields in any two-term representation are transverse. We allow four-coordinate dependence for every Maxwell field and every scalar, and independently chosen denominators. This result holds over the original differential field.

**A second obstruction.** Even when the denominators have no equations at all, a two-term representation with two nonzero longitudinal Maxwell components requires both travelling profiles to be inverse squares of affine phases. The free wave equations exclude this possibility as well. The necessity result alone makes no existence claim for two longitudinal components with other choices of scalars.

## Scope

Use the [free, flat, four-dimensional equations and Cartesian conventions](crossing-waves.md#1-setting-and-interpretation). Consider only the axial sector $K=L=0$, written as

$$
W=P(u)X^4+2H X^2Y^2+R(v)Y^4,\qquad P_u R_v\ne0.
$$

The background $H=M/2$ is constant. In the specified frame $Q_{xz}=Q_{yz}=0$ and $Q_{zz}=-4H/3$. We work locally over a field of characteristic zero with four commuting derivations $\partial_u,\partial_v,\partial_\ell,\partial_r$. Only the derivatives in the indicated direction can be nonzero for $P$ and $R$. For example one can use complex meromorphic germs. All counts are for identities in this field. A pole or removable singularity of a formula at an individual event needs separate treatment.

Each term is $A^2/S$ with $S\ne0$ and $A=a X^2+2bXY+c Y^2$. The equations are

$$
a_\ell=b_u,\qquad b_\ell=c_u,\qquad c_r=b_v,\qquad b_r=a_v,\qquad S_{uv}=S_{\ell r}.
$$

Write the second term as $B^2/T$, with coefficients $d,e,f$. The four Maxwell equations apply to both fields. We first omit the scalar equations. In particular the two scalars are not required to share the symmetry of $W$.

The [previous classification](independent-scalars.md) already handles $b=0$ or $e=0$. For two free scalar waves it implies $H=b=e=0$ on this branch. One square is impossible. The lower bound left to prove is the impossibility of $be\ne0$.

The upper bounds are short. For $H=0$ use $X^2,Y^2$ and denominators $1/P,1/R$. Otherwise add the term $(2XY)^2/(2/H)$. These are constant Maxwell fields with free scalar waves. With only one scalar required to be a free wave [two terms suffice](../../PhysicsCAS/DuoFit.lean) for every $H$.

## 1. Algebraic reduction

Suppose $be\ne0$. Set $x=1/S$ and $y=1/T$. The odd coefficients give $xab+yde=xcb+yfe=0$. Hence $af=cd$. Neither endpoint of either field vanishes, by the equations for $P,R$. Temporarily choose $p^2=P$. With $q=cp/a$ we have $q^2=R$ and

$$
(a,b,c)=(pU,b,qU),\qquad (d,e,f)=(pV,e,qV).
$$

The signs of $p,q$ are correlated. The endpoint and odd equations yield

$$
xU^2+yV^2=1,\quad xUb+yVe=0,\quad Ue-bV\ne0.
$$

Put $w=pq$ and $t=(H-w)/2$. The middle equation says $t=xb^2+ye^2$. Multiplying the odd equation by $bV+eU$ gives $be=-tUV$, so $t\ne0$. With $r=1/t$ this implies

$$
S=U^2+rb^2,\qquad T=V^2+re^2,\qquad UV+rbe=0.
$$

For example $x b^2=t(1-xU^2)$ follows by multiplying the odd equation by $b$ and using $be=-tUV$.

If $P$ is a nonsquare, [CrossQuadratic](../../PhysicsCAS/CrossQuadratic.lean) constructs the extension by $\omega^2=P$. Extend each derivative by $\partial\omega=(\partial P)\omega/(2P)$. Mixed derivatives still commute, by the logarithmic derivative identity. [CrossFieldMap](../../PhysicsCAS/CrossFieldMap.lean) transports the hypotheses. Contradictions and polynomial identities in the original profiles then descend by injectivity. See [alignment](../../PhysicsCAS/AxialAlign.lean) and [recovered scalar norms](../../PhysicsCAS/AxialLift.lean).

## 2. What Maxwell alone forces

Normalize the null derivatives and define two speeds,

$$
D=\frac{p}{p_u}\partial_u,\qquad E=\frac{q}{q_v}\partial_v,\qquad
Z=D-E,\qquad A=\frac{p^2}{p_u},\quad C=\frac{q^2}{q_v}.
$$

Here $A,C$ denote speeds only in sections 2 and 3. The normalized derivatives commute with each other and with the transverse derivatives. We have $Dw=Ew=w$. The Maxwell equations become

$$
Db=A U_\ell,\quad Eb=C U_r,\quad A b_\ell=w D U,\quad C b_r=w E U
$$

and likewise for $(V,e)$. Apply $E$ to the third equation and $D$ to the fourth. The two results give

$$
AC U_{\ell r}=w(DU+EDU)=w(EU+DEU).
$$

Thus $ZU=ZV=0$ and $Z(be)=0$. Let $\rho=DA/A$, $\sigma=EC/C$. Then $E\rho=D\sigma=0$.

At least one of $DU,DV$ is nonzero. Otherwise $b_\ell=e_\ell=U_{\ell\ell}=V_{\ell\ell}=0$. Since $(UV)_\ell=0$, differentiating twice gives $U_\ell V_\ell=0$, hence both vanish. Now $Db=De=0$ contradicts $be=-t UV$ since $Dt=-w/2\ne0$.

Exchange columns if necessary so $DU\ne0$. We show $\rho+\sigma=0$. The first consequence of $ZU=ZV=0$ is $A(be)_\ell=C(be)_r$. Both derivatives of $be$ are killed by $Z$. Applying $Z$ to this equality gives $(\rho+\sigma) A(be)_\ell=0$. If the sum were nonzero, $(be)_\ell=0$. Since $Zb_\ell=-\rho b_\ell$ and $Ze_\ell=-\rho e_\ell$, differentiate this zero equality by $Z$ and use $Z(be)=0$. This gives $2 e b_\ell Zb=0$. Both $b_\ell$ and $b_r$ are nonzero. Consequently $Zb=0$, and the equations $Zb_\ell=-\rho b_\ell$, $Zb_r=\sigma b_r$ force $\rho=\sigma=0$, a contradiction.

Now $\rho=-\sigma$ is killed by $D,E$. Suppose $\rho\ne0$. Apply $Z$ to the mixed equation for $U$ above. Since $Z(AC)=2\rho AC$, we get $U_{\ell r}=0$ and $D^2U=-DU$. Differentiating $A b_\ell=w DU$ by $D$ gives

$$
A^2 U_{\ell\ell}=w((1-\rho)DU+D^2U)=-w\rho DU.
$$

The right side is nonzero and killed by $Z$. The left has nonzero logarithmic derivative $2\rho$ along $Z$, a contradiction. So both speeds are constant. Finally $Zb=A U_\ell-C U_r$ gives $Z^2 b=0$, and similarly for $e$. Applying $Z$ once more to $Z(be)=0$ gives $Zb\,Ze=0$, hence both vanish.

This proves an obstruction involving only the original profiles,

$$
2P P_{uu}=3P_u^2,\qquad 2R R_{vv}=3R_v^2 .
$$

For example $z=-2P/P_u$ has $z_u=1$ and $(Pz^2)_u=0$. The converse to this profile identity also holds. On an ordinary real interval with nonzero motion these are exactly inverse squares of affine phases. In particular a nonconstant polynomial, a sinusoid or an exponential profile rules out this branch, regardless of the choice of denominators. See [normalization](../../PhysicsCAS/AxialNormalize.lean), [active branch](../../PhysicsCAS/AxialActive.lean), [all modes](../../PhysicsCAS/AxialModes.lean), [descent](../../PhysicsCAS/AxialDescend.lean) and [the first theorem](../../PhysicsCAS/Axial.lean).

## 3. How the free scalar equations remove the exception

Use $\mathcal L=A\partial_\ell$. On $U,b,V,e,w,t,r$ one has $Z=0$ and $\mathcal L=C\partial_r$ in the sense of equal derivatives. This extends by the product rule to $S,T$. Thus the scalar wave equations give

$$
w D^2 S=\mathcal L^2 S,\qquad w D^2 T=\mathcal L^2 T.
$$

Each column $(u,z)$ in $\{(U,b),(V,e)\}$ satisfies $\mathcal L u=D z$ and $\mathcal L z=w D u$. Here $u,z$ name column entries, not spacetime coordinates. Put $k=wr$, a new dimensionless variable unrelated to the already zero odd coefficient. Then

$$
D w=w,\quad D k=k(k+2)/2,\quad D r=r k/2,\quad
\mathcal L w=\mathcal L k=\mathcal L r=0.
$$

Write $N$ for the matrix with these two columns. Since $N$ is invertible, choose $\alpha,\beta,\gamma,\delta$ by

$$
DN=\begin{pmatrix}\alpha&\beta/w\\\gamma&\delta\end{pmatrix}N,\qquad
\mathcal L N=\begin{pmatrix}\gamma&\delta\\w\alpha&\beta\end{pmatrix}N .
$$

Differentiating $\det N$ and using commutation gives the conservation equation

$$
D(\beta+\gamma)=\mathcal L(\alpha+\delta).
$$

For columns $(u,z),(v,y)$ define $I=uv+rzy$. The three entries of the symmetric matrix of this form on the basis of columns are $S,0,T$. Each solves the reduced wave equation. Expand $2(wD^2-\mathcal L^2)I$ using the column relations. The second derivatives cancel, leaving

$$
4(1-k)(w Du Dv-Dz Dy)-2w(uDv+vDu)+2k^2(zDy+yDz)+k^2(k+1)zy=0.
$$

The resulting bilinear form vanishes on a basis. Its coefficients give the first three equations below. Differentiating the off-diagonal identity in both directions and eliminating $Ue+Vb$ gives the fourth.

$$
\begin{aligned}
(1-k)(w\alpha^2-\gamma^2)&=w\alpha,\\
2(1-k)(\alpha\beta-\gamma\delta)&=\beta-k^2\gamma,\\
4(1-k)(\beta^2-w\delta^2)+4k^2w\delta+wk^2(1+k)&=0,\\
(4\alpha-4\delta-k)w(\delta+k\alpha)&=4(\gamma-\beta)(\beta+k\gamma).
\end{aligned}
$$

These reductions are checked in [AxialContour](../../PhysicsCAS/AxialContour.lean), [AxialMedium](../../PhysicsCAS/AxialMedium.lean), [AxialSignal](../../PhysicsCAS/AxialSignal.lean), [AxialEnergy](../../PhysicsCAS/AxialEnergy.lean) and [AxialConservation](../../PhysicsCAS/AxialConservation.lean).

## 4. Two algebraic branches, neither compatible

Set $h=1-k$ and $(a,b,c,d)=(2h\alpha-1,2h\beta,2h\gamma,2h\delta-k^2)$. Completing squares gives $wa^2-c^2=w$, $ab=cd$, $b^2-wd^2=-wk^2$. Hence $(b,d)=\pm k(c,a)$. For instance $(wad-bc)^2=w^2k^2$, $wb=(wad-bc)c$, $wd=(wad-bc)a$.

The compatibility equation now determines $\alpha$ and $\delta$ rationally in $k$. In particular $\mathcal L(\alpha+\delta)=0$. For the transverse trace $B=\beta+\gamma$ the two branches give

| Sign | $\alpha$ | $\delta$ | $B^2/w$ |
|---|---|---|---|
| $+$ | $k/(8k+12)$ | $k\alpha-k/2$ | $k(k+1)^2(k+3)(k+4)/(16(k-1)(2k+3)^2)$ |
| $-$ | $-k(k+3)/(4(k-1)(k+1))$ | $\alpha-k/4$ | $k(k+3)(k^2-k-4)/(16(k+1)^2)$ |

Call the last column $f(k)$. Conservation requires $D B=0$ and hence

$$
f(k)+\frac{k(k+2)}{2}f'(k)=0.
$$

Both rational functions on the left are nonzero as functions. At $k=-2$ they take the values $1/12$ and $-1/4$. The denominators in the table are nonzero there. This single check suffices. Either $D k=0$, so $k=-2$ since $k\ne0$, or $k$ is transcendental over the constants of $D$ and no nonzero constant-coefficient polynomial can vanish at $k$. The latter follows by differentiating a minimal relation in characteristic zero. Thus all divisions are justified and neither branch survives. See [orientation](../../PhysicsCAS/AxialBoost.lean), [branches](../../PhysicsCAS/AxialBranches.lean) and [trace](../../PhysicsCAS/AxialTrace.lean).

This closes the last case for **two free scalar waves in the axial sector**. The argument relies on their wave equations in section 3. With independent denominators of finite separation rank, the profile obstruction in section 2 still applies. The exceptional profiles require a separate argument in that wider model.

## 5. Independent search for the last contradiction

Given the four equations at the end of section 3, use the coordinates $x=\beta^2/w,\ y=\beta\gamma/w,\ z=\gamma^2/w$. Project the mixed equation by multiplying by $\beta/w$ and $\gamma/w$. Add $xz-y^2=0$. These are necessary conditions and do not require division by either $\beta$ or $\gamma$. The [input](../../examples/trace/wave.toml) sets $F=\alpha+\delta$, $O=x+2y+z$. It contains neither the sign equations nor the rational formulas in section 4.

For each of $F,O$, [trace](../../docs/trace.md) looks for a linear dependence of $1,V,V^2$ modulo the span of monomial multiples of the equations over $\mathbb Q(k)$. At hidden degree three neither projection succeeds. At degree four both give quadratics. The coefficient matrices of the equations on the supports connected to the questions have 120 rows, 109 columns and rank 93. The [exact identities](../../reports/axial/wave.json) retain their scalar content and all multipliers. For instance the flux polynomial is

$$
k^2(k+1)(3k^2+8kF+5k+12F)(k^3+4k^2F+2k^2+5k-4F).
$$

A nonzero coefficient suffices to conclude $\mathcal L F=0$. This forces $DO=-O$. The two factors of the observable polynomial involving $O$ recover the two values in the table. Differentiation of each factor and a polynomial Bézout identity exclude both. All phase factors used in the argument are either nonzero by $k\ne0$ or coprime to $k(k+2)/2$. Repeating the calculation [without the guard](../../reports/axial/node.json) yields the necessary condition $k=0$.

The [automatically generated proof](../../PhysicsCAS/TraceWave.lean) checks the polynomial identities and the contradiction in Lean. The [application to the reduced equations](../../PhysicsCAS/TraceAxial.lean) starts with the two independent columns. Its [Nanoda receipt](../../reports/axial/automatic.json) checks this route separately from section 4. The supplied conservation law and the choice of the three quadratic coordinates are part of the problem formulation.

## Interpretation and verification

The [type N result of Godazgar et al.](https://arxiv.org/abs/2010.02925) concerns one square for vacuum type N solutions. [Hogan and Puetzfeld](https://arxiv.org/abs/2210.14968) study Einstein–Maxwell waves sharing wave fronts. [Wang and Zhang](https://arxiv.org/abs/2612.50903) compare different minimal double-copy structures for Rindler fluids through second order in gradients. Here the background is fixed and flat, the field equations are linear, and the count is exact within the stated ansatz. We do not derive interacting gravity from electromagnetism. We have not established priority. The case of nonzero off-diagonal longitudinal coefficients lies outside this theorem.

~~~sh
scripts/setup
scripts/kernel PhysicsCAS.Axial Cross.Axial.classification --threads 2
scripts/kernel PhysicsCAS.AxialWaves Cross.Axial.free_classification --threads 2
scripts/kernel PhysicsCAS.TraceAxial Cross.Axial.automatic_pair --threads 2
scripts/trace --verify
scripts/trace --replay
~~~

The first two kernel checks independently replay the full dependency closures of the [profile theorem](../../reports/axial/axial.json) and [wave theorem](../../reports/axial/waves.json). The [automated experiment](../../docs/trace.md) checks the algebraic constraints against differential conservation separately. A replay checks saved receipts and regenerates the experiments. It does not rerun the second kernel.
