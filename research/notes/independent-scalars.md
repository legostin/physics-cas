# When can two independent scalars absorb a longitudinal spin-two background?

[Theorems](../../PhysicsCAS/DuoBounds.lean) · [Separation test](../../docs/separate.md) · [Examples](../../examples/separate/) · [Receipts](../../reports/duo/) · [Shared scalar](crossing-waves.md)

**Result.** Two counterpropagating free spin-two profiles on flat spacetime leave three constant longitudinal coefficients. For two plane Maxwell squares an arbitrary scalar denominator in just one term can absorb exactly one of these coefficients. If both denominators are free waves, none can be absorbed. The same obstruction holds even if each denominator is allowed an arbitrary finite sum of separated products. We give explicit upper bounds and two extensions beyond plane Maxwell factors.

The statement concerns an exact representation of solutions of linear field equations. A count of terms is a property of the representation. It does not count particles or fundamental forces.

## Model and the count

Work in a characteristic-zero differential field with four commuting derivations $D_u,D_v,D_\ell,D_r$. Use the [Cartesian dictionary](crossing-waves.md#1-setting-and-interpretation) and a fixed propagation axis. The plane, free target is

$$
W=P(u)X^4+2K X^3Y+M X^2Y^2+2L XY^3+R(v)Y^4,\qquad P_u R_v\ne 0.
$$

$K,M,L$ are constant. Functions of $u$ are killed by the other three derivations, and similarly for $v$. A nonzero denominator must be invertible in the field. For meromorphic germs this allows isolated zeros. Claims about regularity across a zero require a separate argument.

We seek

$$
W=\frac{A^2}{S}+\frac{B^2}{T},\quad
A=aX^2+2bXY+cY^2,\quad B=dX^2+2eXY+fY^2 .
$$

Scalars are chosen independently and may coincide. The free scalar equation is $S_{uv}=S_{\ell r}$. The source-free Maxwell equations are $a_\ell=b_u$, $b_\ell=c_u$, $c_r=b_v$, $b_r=a_v$, and likewise for $B$. A plane Maxwell field has $a=a(u), b$ constant and $c=c(v)$. The transverse condition on a Maxwell field is $b=0$. A transverse field can depend on the transverse coordinates.

Write $k=K/2,\ l=L/2,\ H=M/2$ and $x=1/S,\ y=1/T$. Comparing coefficients gives

$$
P=xa^2+yd^2,\quad R=xc^2+yf^2,\quad k=xab+yde,\quad l=xcb+yfe,
\qquad H=x(ac+2b^2)+y(df+2e^2).
$$

For **plane Maxwell fields**, two terms exist exactly in the following cases.

| Restriction on the scalar denominators | Necessary and sufficient |
|---|---|
| Both arbitrary | $K=L=0$ |
| At most one exempt from the wave equation | $K=L=0$ |
| Both free waves | $K=M=L=0$ |
| Both of finite derivative span as defined below | $K=M=L=0$ |
| Both finite sums of separated products, with no fixed cap | $K=M=L=0$ |
| Each depends on at most one phase | $K=M=L=0$ |

With **arbitrary Maxwell fields and at least one transverse**, the last four rows still hold. For two free scalars both Maxwell fields are then transverse. With finite derivative span and no wave equations the latter conclusion can fail. For instance take $P=p(u)^2$, $R=q(v)^2$, $A=p X^2+q Y^2$, $B=2XY$, $S=1$ and $T=-2/(p q)$. The two middle terms cancel, and $T$ is separated.

[One square is always impossible](../../PhysicsCAS/CrossRoots.lean) under the two motion hypotheses, even for arbitrary Maxwell fields and arbitrary scalar. When two terms fail in the table, three suffice over a field containing a square root of the constant $M^2-8KL$. In particular this gives exact counts over complex meromorphic germs. For the two rows allowing a free choice of one denominator, three suffice over the original field. We prove a four-term upper bound in the other rows without any root assumption. We do not assert that four is ever necessary.

For the rows allowing nonplanar Maxwell fields with a transverse factor, the corresponding three-term upper construction has at least one transverse factor. The [follow-up on axial waves](axial-waves.md) proves the free-scalar count for $K=L=0$ with both Maxwell fields unrestricted. It also gives a necessary profile condition for nonzero $be$ with arbitrary scalars.

## Explicit witnesses

If $K=L=0$ use

$$
A=(P-H)X^2+(H-R)Y^2,\quad B=X^2+Y^2,\quad
S=P+R-2H,\quad T=\frac{P+R-2H}{PR-H^2}.
$$

Differentiating in $u$ proves both $S$ and $PR-H^2$ are nonzero in the field. Expanding verifies the four-degree identity. $S$ solves the wave equation, and

$$
T_{uv}=\frac{-2H(P-H)(R-H)}{(PR-H^2)^3}P_uR_v .
$$

Thus the second scalar is free precisely at $H=0$. If all three coefficients vanish one can simply take $A=X^2,\ B=Y^2,\ S=1/P,\ T=1/R$. None of these constructions needs roots of the travelling profiles. See [DuoFit](../../PhysicsCAS/DuoFit.lean) and [DuoClassification](../../PhysicsCAS/DuoClassification.lean).

For any target, subtract the square of $kX^2+2XY+lY^2$ to remove $K,L$. The residual has the same two derivatives and the preceding formula applies. This gives [three terms with at most one scalar exempt](../../PhysicsCAS/DuoBounds.lean).

For three terms with **each denominator depending on at most one phase**, choose a nonzero constant $t$ solving $t^2-Mt+2KL=0$. Then

$$
W=\frac{(KX^2+tXY+LY^2)^2}{t}
 + \frac{(X^2)^2}{(P-K^2/t)^{-1}}+
 \frac{(Y^2)^2}{(R-L^2/t)^{-1}}.
$$

Such a $t$ exists under the discriminant hypothesis unless $M=KL=0$. In that case suppose $L=0$. Use

$$
P X^4+2K X^3Y=
\frac{((P+1)X^2+2KXY)^2}{4}
+\frac{((P-1)X^2+2KXY)^2}{-4}
$$

and the remaining $Y$ term. If $K=0$, exchange the endpoints. Finally, in any field write $W=X^2(PX^2+2KXY+MY^2)+Y^2(2LXY+RY^2)$ and expand each product as a difference of two squares. These are [checked constructions](../../PhysicsCAS/DuoThree.lean).

## Obstructions

### 1. Plane Maxwell factors

The [alignment argument](../../PhysicsCAS/DuoAlignment.lean) uses only the five coefficient equations. If $b\ne0$, then $ae-bd$ and $ce-bf$ are nonzero. For example, if $a/b=d/e=z$ in cross-multiplied form, then $P=zk$ and $Hz=z^2l+2k$. Since $P$ varies, $k$ is nonzero and $z$ varies, which precludes the second equality with constant coefficients.

Differentiating $P,k$ in $v$ gives $x_v a=y_v d=0$. Differentiating $R,l$ in $u$ gives $x_u c=y_u f=0$. If both weights were stationary in $v$, the equations for $l,H$ and $ae-bd\ne0$ would force $c_v=f_v=0$, contradicting $R_v\ne0$. Likewise for $u$. Thus at least one of $a,d$ and at least one of $c,f$ vanish.

In fact $a=c=0$. If $d=0$ then $a\ne0$. If $c=0$, then $f\ne0$, $y_u=0$, and $H_u=0$ forces $x_u=0$. If $f=0$, then $c\ne0$, $x_u=0$ and $k_u=0$ forces $a_u=0$. Both contradict motion. Exchange the two axes to obtain the assertion for $c$. See [DuoBackground](../../PhysicsCAS/DuoBackground.lean). It follows that $K=L=0$ in every plane representation, even with arbitrary scalars. At least one of $b,e$ vanishes.

### 2. Independent of plane symmetry when one field is transverse

Let $b=0$ and $e\ne0$. Define $t=ye^2$ and $o=kl+2t^2-Ht$. Then $o=-xact$, $Pt=k^2+xa^2t$, $Rt=l^2+xc^2t$. If $a$ or $c$ vanishes, $o=0$ fixes $t$ by a constant polynomial and one profile is constant. Thus $z=a/c$ is defined and nonzero. We have

$$
P=(k^2-zo)/t,\qquad R=(l^2z-o)/(zt),\qquad
\partial_v(z_u/z)=0.
$$

The last equation uses just $a_v=c_u=0$ from Maxwell. The Jacobian of $(P,R)$ in $(z,t)$ is
$o((k-lz)^2+4t^2z)/(z^2t^3)$, nonzero by independent motion. Differentiating the inverse chart and imposing the last equation gives

$$
(3t-H)(k-lz)(k+lz)=0.
$$

$t$ and $z$ each vary, since the two profile derivatives have rank two. Hence $k=l=0$, so $d=f=0$. Maxwell now forces $e$ constant. The endpoint equations $P=xa^2,\ R=xc^2$ imply plane symmetry of $A$ as well. For example $a_\ell=0$ fixes $x_\ell$ to zero via $P$, then $R$ fixes $c_\ell$ to zero. Use the other transverse direction in reverse. See [reduction](../../PhysicsCAS/DuoReduction.lean), [factorization](../../PhysicsCAS/DuoFactor.lean), [symmetry](../../PhysicsCAS/DuoOne.lean) and the [independent generated test](../../examples/separate/ratio.lean).

### 3. The obstruction from finite derivative span

Put $D=D_u,E=D_v$. Call $S$ of finite derivative span when $S$ belongs to a finite-dimensional vector space over $\ker E$ stable under $D$. This property is preserved by addition, multiplication and differentiation by $D$. For $E(DS)=0$ the span of $1,S$ suffices. For any finite sum $\sum_i a_i b_i$ with $E a_i=D b_i=0$ the span of the $b_i$ suffices. The two scalar spaces can be different. [Formal definitions and closure](../../PhysicsCAS/DuoRankBase.lean).

**Pole lemma.** If $E p=D q=0$, $D p,E q\ne0$ and $h$ is a nonzero constant, $1/(pq-h)$ has infinite derivative span.

Indeed, multiply by $-p$ to get $r=1/(h/p-q)$. Then $D r=\lambda r^2$ with $0\ne\lambda=-D(h/p)\in\ker E$. A stable space containing $r$ contains all positive powers of $r$. These are linearly independent over $\ker E$ since $E r\ne0$. To see this, differentiate a putative minimal polynomial using $E$. The derivative polynomial has strictly smaller degree and is nonzero in characteristic zero. See [DuoRankPole](../../PhysicsCAS/DuoRankPole.lean) and [CrossPolynomial](../../PhysicsCAS/CrossPolynomial.lean).

For the branch with one nonzero longitudinal Maxwell component, take $b=0$, $e\ne0$ as above. The weight $x$ is fixed in $u,v$ by the endpoints. Hence $H=xac+2y e^2$. If $H\ne0$, then $1/((xa)c-H)=-T/(2e^2)$ violates the pole lemma. See [DuoRankPlane](../../PhysicsCAS/DuoRankPlane.lean).

Now take $b=e=0$, with no plane assumption. Maxwell gives $a_v=d_v=c_u=f_u=0$. Assume $H\ne0$, and set

$$
G=PR-H^2,\qquad U=Ha-Pc,\qquad V=Hd-Pf .
$$

The coefficient equations give $G=xy(af-cd)^2\ne0$ and

$$
U^2=G(PS-a^2),\qquad V^2=G(PT-d^2),\qquad UV=-Gad .
$$

If $a=0$, then $c\ne0$ and $1/G=S/(Pc^2)$ has finite derivative span, a contradiction. The same applies to $d=0$. Otherwise differentiate $Pcf+Rad=H(af+cd)$ in $v$ and square. We obtain

$$
(R_v a d)^2 =
G\left[P\big(c_v^2 T+f_v^2 S\big)-(c_v d+f_v a)^2\right].
$$

The left side is nonzero with a separated reciprocal. The expression in brackets has finite derivative span whenever $S,T$ do. This would give finite derivative span for $1/G$, contradicting the pole lemma with $h=H^2$. The argument uses neither a positivity inequality nor any dimension bound chosen in advance. See [DuoRankGram](../../PhysicsCAS/DuoRankGram.lean) and [the theorem](../../PhysicsCAS/DuoRank.lean).

### 4. Free scalars, including possible transverse dependence

With plane Maxwell numerators, both weights inherit plane symmetry. Differentiating the representation transversely and eliminating one square would otherwise express the target as a single Maxwell square. This contradicts the [one-term lower bound](../../PhysicsCAS/CrossRoots.lean). Thus the wave equations reduce to $S_{uv}=T_{uv}=0$ and section 3 applies. One longitudinal Maxwell component cannot survive even at $H=0$ in this branch. In that case $T=-2e^2/(xac)$ has nonzero mixed derivative.

With both Maxwell fields transverse and $H\ne0$, at least one transverse derivation still kills both weights. To see this, apply $D_r,D_\ell,D_r D_\ell$ to $Pcf+Rad=H(af+cd)$. The first two derivatives act only on $(a,d)$ and $(c,f)$ respectively. If both pairs of derivatives are nonzero, elimination gives $G(af+cd)=0$. Differentiating $af+cd=0$ in $r$ and using $af-cd\ne0$ in the coefficient equations gives a contradiction. Therefore one transverse derivation fixes all Maxwell coefficients and the weights. The scalar wave equations again give zero mixed derivatives. [DuoSlopes](../../PhysicsCAS/DuoSlopes.lean) and [DuoTransverse](../../PhysicsCAS/DuoTransverse.lean) prove the reduction. The wave proof also has a separate [direct calculation](../../PhysicsCAS/DuoNoMiddle.lean) which bypasses the finite-span argument.

## Physical interpretation and provenance

The [Weyl double copy for gravitational waves](https://arxiv.org/abs/2010.02925) includes a one-square result for vacuum type N. [Chacón, Nagy and White](https://arxiv.org/abs/2103.16441) develop a twistor formulation. [Hogan and Puetzfeld](https://arxiv.org/abs/2210.14968) consider plane-fronted Einstein–Maxwell waves with shared fronts. [Wang and Zhang](https://arxiv.org/abs/2612.50903) distinguish different minimal scalar structures for relativistic Rindler fluids through second order in gradients. Our hypotheses are a fixed flat linear system with two independently varying profiles and a constant longitudinal column. We have not established historical priority for these classifications.

With this convention $Q_{xz}=-i(K+L)$, $Q_{yz}=K-L$, $Q_{zz}=-2M/3$. If both profiles vary, a nonzero $Q_{zz}$ alone can therefore distinguish the free-scalar and one-exempt classes with two plane Maxwell fields and $Q_{xz}=Q_{yz}=0$. This is a conditional discriminant in the model. No experimental identification of the scalars is assumed. Infinite exact span supplies no positive uniform lower bound for approximation error at a fixed finite set of samples.

## Reproduction

~~~sh
scripts/setup
scripts/separate --verify
scripts/separate --replay
scripts/kernel PhysicsCAS.DuoBounds Cross.Duo.counts --threads 2
scripts/kernel PhysicsCAS.DuoRank Cross.Duo.rank_classification --threads 2
scripts/kernel PhysicsCAS.DuoOne Cross.Duo.partial_classification --threads 2
~~~

The [counts](../../reports/duo/counts.json), [rank](../../reports/duo/rank.json), [wave](../../reports/duo/classification.json), [transversality](../../reports/duo/one.json) and [generic test](../../reports/duo/criterion.json) records contain hashes of local modules and kernel export streams. Replaying compares recorded evidence and regenerates the examples. Only a fresh kernel run repeats the independent proof check. See the [Russian guide](../../docs/separate.md) for the boundary between the symbolic search and Lean.
