# A sharp threshold for matching two kinds of plane waves

[Study 119](../119-edges.md) · [Integer theorem](../../PhysicsCAS/EdgeInteger.lean) · [Real threshold](../../PhysicsCAS/EdgeThreshold.lean) · [Numerical controls](../../reports/edges/controls.json)

The construction in [Study 118](beams-en.md) gives identical neutral scattering for a vacuum wave and a conformally flat electromagnetic wave. Its original sufficient condition was $n>34+2\varepsilon^2$. In this specific family the **first admissible positive integer is 3**, uniformly for $0<\varepsilon\le1$. All integers from 3 onwards work. At 1 or 2 even a pointwise real source is impossible.

## Real scales

For $n\ge2$ the two optical edges, each of length $1/n$, have disjoint interiors. Use the smooth step $S(x)=\eta(x)/(\eta(x)+\eta(1-x))$ with $\eta(x)=e^{-1/x}$ for $x>0$ and zero elsewhere. Write
$$
h(t)=S(4t)S(4(1-t)),\quad H=\int_0^1h=\tfrac34,\quad
J(t)=\int_0^t(t-y)h(y)\,dy,
$$
$$
T(t)=(t-\tfrac12)h(t),\quad G(t)=J(4t-1)-J(4t-2),
$$
$$
w=\varepsilon(T(ns)-T(n(1-s))),\quad g=G(ns)+G(n(1-s))-H,\quad C=1-\mu\varepsilon^2g.
$$

`Match` requires $C>0$, equality of the integrated inverse squared radii and a real function $A$ with $A^2=w'^2-C''/C$. `Solution` additionally requires a strictly positive radicand for the signed field $A=w'\sqrt{1+\mu g''/(n^2C)}$ and an actual smooth realization with identical transfer data.

The largest admissible tuning is $\mu_*=1/\max_{[0,1]}(\varepsilon^2G-G'')$. Let
$$
P=\int_0^1(\cosh(2\varepsilon T)-1),\quad
Q(a)=\int_0^1((1-a\varepsilon^2G)^{-2}-1),\quad
R(a)=(1-a\varepsilon^2H)^{-2}-1.
$$
The integrated mismatch times $n$ is $2Q(\mu)+(n-2)R(\mu)-2P$, strictly increasing on $[0,\mu_*]$. The critical scale is
$$
n_*=2+2(P-Q(\mu_*))/R(\mu_*).
$$
A unique `Match` tuning exists iff $n\ge n_*$. A unique `Solution` tuning exists iff $n>n_*$. Uniqueness is for $\mu$. The strict condition excludes zero radicands by definition. Whether another smooth choice of sign works at equality is separate. The regime $1<n<2$ is outside this analysis.

## Proof and validation

Reflection pairs the two halves of the smooth step. Polynomial bounds on the paired integrand imply $391/15360\le\int_0^1T^2\le19/512$. Combined with $n\int_0^1g=3(n-1)/4$, quadratic bounds on the hyperbolic cosine and a bound on the inverse square, this gives
$$
2<n_*\le1+7(16+\varepsilon^2)/60<3.
$$
For any match at $n\ge2$ the [inverse estimate](../../PhysicsCAS/EdgeScale.lean) gives
$$
1454911/23040000\le\mu(n-1)\le U=3211/27648,\qquad
0\le4P/(3\varepsilon^2)-\mu(n-1)\le3U^2\varepsilon^2/(2(n-1)).
$$

At $\varepsilon=1$ the [directed integer computation](../../physics_cas/edges_enclose.py) places $n_*$ between 2.27027 and 2.27038. In the [sample Lean proof](../../examples/edges/over.lean) the three normalized integral enclosures are explicit hypotheses. Neither the integer theorem nor the symbolic real threshold depends on these evaluations. Numerical integration of the three transfer matrices and a separate quadrature provide additional checks.

This parameter threshold concerns one exact construction with specified measurements. No physical equivalence of the fields or claim of priority follows.

~~~sh
uv run --locked python -m physics_cas edges examples/edges/fit.toml --verify
scripts/edges --replay
~~~
