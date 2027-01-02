# When do crossing free spin-two waves come from two Maxwell fields?

[Coordinate dictionary](../../PhysicsCAS/CrossCartesian.lean) · [Classification](../../PhysicsCAS/Crossing.lean) · [Data test](../../PhysicsCAS/CrossTest.lean) · [Sampling theorem](../../PhysicsCAS/CrossResolve.lean) · [Higher degrees](plane-products.md) · [Run the experiments](../../docs/crossing.md)

**Question.** Suppose a linear, vacuum spin-two field on flat four-dimensional spacetime is invariant under translations in two transverse directions. Its two travelling profiles both vary. Can the entire field be written as a symmetrized, trace-free product of two source-free Maxwell fields divided by one scalar? We allow both factors and the scalar to depend on all four coordinates.

**Answer.** The longitudinal column must vanish. Even allowing an arbitrary nonzero scalar cannot remove a constant longitudinal component. In fact both Maxwell factors must inherit plane symmetry and the scalar must be constant. Over a field with square roots this condition suffices. There the exact minimum number of Maxwell squares sharing one scalar is two for a zero longitudinal column and three otherwise. The precise square-class obstruction over smaller fields is given below.

These are statements about an ansatz for free classical fields, with a fixed propagation axis. No experiment or dynamical coupling of matter to gravity is inferred.

## 1. Setting and interpretation

For comparison, [Luna, Monteiro, Nicholson and O'Connell](https://arxiv.org/abs/1810.08183) study vacuum type D. [Godazgar et al.](https://arxiv.org/abs/2010.02925) establish a type N result. [Chacón, Nagy and White](https://arxiv.org/abs/2103.16441) also give examples of types I and II in the twistor construction. The distinction between a mixed product and a sum of squares, and the need to control the equations obeyed by the factors, are familiar in this literature.

The preprint of [Wang and Zhang](https://arxiv.org/abs/2612.50903) compares minimal structures for relativistic Rindler fluids through second order in gradients. In particular it distinguishes shared and distinct scalars. Here the equations are exact within a flat linear model, with no fluid expansion. The shared-scalar restriction matters. Our theorem alone gives no lower bound of three for squares with separate denominators. The [independent scalar study](independent-scalars.md) proves such bounds for plane Maxwell fields and when at least one Maxwell field is transverse. Priority for the classification in this note is open.

Let $\mathbb F$ be a characteristic-zero field with four commuting derivations. A constant is killed by all four. For the Cartesian interpretation choose a constant $i$ with $i^2=-1$ and put

$$
u=t-z,\quad v=t+z,\qquad
D_\ell=\tfrac i2(\partial_x+i\partial_y),\quad
D_r=-\tfrac i2(\partial_x-i\partial_y).
$$

The other two derivations are $D_u=\partial_u$ and $D_v=\partial_v$. The algebraic statements require only the derivations. For example, one may use a differential field of meromorphic germs. Nonzero in that field means nonzero as a germ. Pointwise nonvanishing is a stronger requirement.

In a fixed inertial frame write $F=E+iB$ for the complex Maxwell vector. It satisfies

$$
\nabla\cdot F=0,\qquad \partial_t F=-i\nabla\times F.
$$

Represent free spin two by a complex symmetric trace-free matrix $Q$ whose **columns** obey the same two equations. This is the electric/magnetic curvature description of the flat free system, in the sign convention just specified. We do not solve a nonlinear metric reconstruction problem.

For auxiliary variables $X,Y$, set $\nu=((X^2+Y^2)/2,(X^2-Y^2)/(2i),iXY)$. Then $\nu^\mathsf T\nu=0$. Write

$$
A=\nu^\mathsf T F=aX^2+2bXY+cY^2,\qquad
W=\nu^\mathsf T Q\nu=P X^4+2K X^3Y+M X^2Y^2+2L XY^3+R Y^4 .
$$

In particular $F=(a+c,i(a-c),-2ib)$ and

$$
Q=\begin{pmatrix}
P+R+M/3&i(P-R)&-i(K+L)\\
i(P-R)&-P-R+M/3&K-L\\
-i(K+L)&K-L&-2M/3
\end{pmatrix}.
$$

For two vectors $F,G$, the product of the quadratic forms represents
$(FG^\mathsf T+GF^\mathsf T)/2-(F^\mathsf TG)I/3$. All products are bilinear. The [formal dictionary](../../PhysicsCAS/CrossCartesian.lean) checks the inverse transforms, product, Maxwell equations and spin-two equations in components.

The Maxwell equations become

$$
D_\ell a=D_u b,\quad D_\ell b=D_u c,\quad
D_r c=D_v b,\quad D_r b=D_v a.
$$

[Plane symmetry of the free target](../../PhysicsCAS/CrossFree.lean) gives $P=P(u)$, $R=R(v)$ and constant $K,M,L$. The notation $P(u)$ only says the other three derivations kill $P$. Assume throughout the classification that $P_u R_v\ne0$. The two profile values can have zeros. For a second Maxwell field write $B=dX^2+2eXY+fY^2$.

## 2. Exact recognition

The following conditions are equivalent.

1. There are source-free Maxwell factors and some $S\ne0$ with $SW=AB$.
2. Such a representation exists with $S=1$.
3. We have $K=M=L=0$ and, for some nonzero constant $\tau$ and $a,c\in\mathbb F$,
   $P=\tau a^2$ and $R=-\tau c^2$.

When a constant $i$ exists the first condition also means that $SW$ is a sum of two Maxwell squares. Use $AB=((A+B)/2)^2+(i(A-B)/2)^2$ and the inverse factorization. This change of basis preserves Maxwell's equations.

Sufficiency of the third condition follows by multiplying $aX^2+cY^2$ and $\tau(aX^2-cY^2)$. The derivative equations on $P,R$ force the required ones on $a,c$. The necessity proof has to rule out factors that break the target's symmetry.

### 2.1. Inheritance of directions

All four extreme coefficients $a,c,d,f$ are nonzero since $ad=SP$ and $cf=SR$. Set

$$
x=b/a,\quad y=c/a,\quad z=e/d,\quad w=f/d,\qquad
k=K/P,\quad m=M/P,\quad n=L/P,\quad \rho=R/P.
$$

The product equations give

$$
x+z=k,\qquad y+w+4xz=m,\qquad xw+yz=n,\qquad yw=\rho.
$$

If a derivation $D$ kills $P,K,M,L$, differentiation with $T=x-z$ gives

$$
Dz=-Dx,\quad Dw=4T Dx-Dy,\quad
(w-y+4xT)Dx=T Dy,\quad D\rho=4yT Dx+(w-y)Dy.
$$

For $D_v$, the last right hand side is nonzero. Therefore
$\Delta=(w-y+4xT)(w-y)+4yT^2\ne0$. Otherwise the equations give $T D_v\rho=0$, followed by $T=0$ and $w=y$, a contradiction. Likewise $y=x^2$ would imply $D_v\rho=0$ by substitution, and exchanging factors excludes $w=z^2$.

For both transverse derivations $D\rho=0$, so the same determinant forces $Dx=Dy=Dz=Dw=0$. Thus the directions already inherit the symmetry, while the amplitudes still have to be controlled. See [CrossRatios](../../PhysicsCAS/CrossRatios.lean).

### 2.2. Maxwell transport eliminates the odd coefficients

Put $\beta=D_r a/a$ and $\delta=D_r d/d$. Maxwell transport gives

$$
a_v/a=x\beta,\quad x_v=(y-x^2)\beta,\quad
a_u/a=(x x_u-y_u)/(y-x^2),
$$

and the same identities with $x,y,a,\beta$ replaced by $z,w,d,\delta$. It follows that $\beta$ and $\delta$ are killed by $D_u,D_v$. For example $D_u\beta=D_r(a_u/a)=0$ by commutation, and $\beta=x_v/(y-x^2)$ has zero transverse derivatives. See [CrossSlope](../../PhysicsCAS/CrossSlope.lean).

Define $J=k(m-k^2)-2n$ and $H=2m-3k^2$. They are constant along $v$ and satisfy

$$
J=T[(y-x^2)-(w-z^2)],\qquad
(\beta+\delta)(T^3+HT)+2(\beta-\delta)J=0.
$$

If $x_v=0$, then $y_v\ne0$ and the differentiated product gives $T=0$. Otherwise $T_v=2x_v\ne0$ and $\beta\ne0$. Differentiating the cubic in $v$ implies $(\beta+\delta)(3T^2+H)=0$. The second factor cannot vanish identically since its derivative would force $T T_v=0$. Hence $\delta=-\beta$ and the cubic gives $J=0$.

In both cases $KMP-K^3-2LP^2=0$. Differentiate in $u$, cancel $P_u$ and differentiate again. We obtain $L=K=0$. See [CrossOdd](../../PhysicsCAS/CrossOdd.lean).

### 2.3. Excluding a residual longitudinal tilt

Now $z=-x$ and $x(w-y)=0$. Suppose $x\ne0$, so $w=y$. Then

$$
Py^2=R,\qquad P(2y-4x^2)=M,\qquad
y_v=4xx_v,\qquad R_v=8Pyx(y-x^2)\beta.
$$

The last equation gives $x_v\ne0$. Its $u$ derivative vanishes. Substitute $2Py_u=-P_u y$, $8Pxx_u=P_u(y-4x^2)$ and $\beta_u=0$. After cancellation one obtains $y^2-7yx^2+8x^4=0$. A $v$ derivative yields $3y=2x^2$, whose next derivative contradicts $xx_v\ne0$. Thus $x=z=0$. See [CrossTilt](../../PhysicsCAS/CrossTilt.lean).

### 2.4. Amplitudes and roots

The Maxwell equations and the inherited ratios now give $a,d$ depending only on $u$, and $c,f$ only on $v$. For instance $D_\ell a=0$ and $D_r c=0$. Since $c/a=y$ has zero transverse derivatives, the missing two equations follow as well. From $ad=SP$ and $cf=SR$ all derivatives of $S$ vanish.

The remaining central equation $af+cd=SM$ has zero $v$ derivative, so $af_v+c_v d=0$. Since $R_v\ne0$, neither $c_v$ nor $f_v$ can vanish. Thus $d/a=-f_v/c_v$ is constant. Differentiating in $u$ and using $P_u\ne0$ gives $f=-(d/a)c$ and $M=0$. Take $\tau=d/(aS)$. A repeated factor would give $2ac=0$, which is impossible. See [rigidity](../../PhysicsCAS/CrossRigid.lean) and [roots](../../PhysicsCAS/CrossRoots.lean).

## 3. Exact counts

Over any such field two mixed products suffice. The identity

$$
W=(PX^2+2KXY+MY^2)X^2+(2LXY+RY^2)Y^2
$$

uses only Maxwell factors. With square roots available for every field element, exactly two squares suffice if $Qe_z=0$, and exactly three are necessary otherwise.

For the three-square upper bound first seek a constant square $(aX^2+2bXY+cY^2)^2$ with interior coefficients $K=2ab$, $L=2bc$, $M=2ac+4b^2$. Solve $t^2-Mt+2KL=0$ with $t=4b^2\ne0$. A nonzero root exists unless $M=KL=0$. The two residual extremes are squares of single travelling modes. In the exceptional case one extreme together with its adjacent term is one mixed product, leaving one travelling square. See [CrossTriple](../../PhysicsCAS/CrossTriple.lean).

The lower bound survives a useful passage to smooth functions. Suppose the profiles vary on a product of two null intervals, the fields and scalar are smooth there, and the scalar is nowhere zero. Pick $u_0,v_0$ separately with $P'(u_0)R'(v_0)\ne0$ and fix the transverse coordinates. Taylor expansion there is a differential ring homomorphism into formal power series in four increments. Pass to its fraction field. The two derivatives and scalar stay nonzero. A nonzero constant longitudinal column stays nonzero, too. Injectivity of the Taylor map on smooth functions is unnecessary. This argument only transfers the exclusion. It gives no global smooth choice of square roots across zeros. This smooth interpretation is an argument in the note, outside the formal differential-field proofs.

## 4. Falsification from interval data

Measure the two complex profiles and the three entries of $Qe_z$. Missing components are allowed. Each real or imaginary channel has a closed interval $[l_j,h_j]$, enlarged on each side by a common nonnegative $\delta$. This is an **absolute component tolerance** in the chosen channels. It is different from the [relative Frobenius distance at one point](half-power.md).

Group readings which must agree, using the same coordinate for the same profile component and a single group per background component. The minimum slack per group is

$$
\max\{0,(\max_j l_j-\min_j h_j)/2\}.
$$

For a group pinned to zero it is $\max\{0,\max_j l_j,-\min_j h_j\}$. Empty groups impose no restriction. Take the maximum over groups. Denote the result by $a$ for the original grouping, $b$ after separately imposing constant $P$, $c$ for constant $R$, and $e$ for vanishing longitudinal column. These last three tests each start from the original grouping.

The precise interval where the base constraints are consistent and **all three** alternatives fail is

$$
a\le\delta<\min(b,c,e).
$$

There any field obeying the stated model and measurements needs at least three shared-scalar squares. For $\delta<\min(b,c)$ both profiles have to vary. A pair therefore predicts zero for *every* unmeasured background component. Closed endpoints matter. At the upper endpoint one of the alternatives is compatible with the interval constraints. This does not establish a global Maxwell representation. If motion cannot be forced, this test may leave the answer open.

The [Lean measurement theorem](../../PhysicsCAS/CrossTest.lean) assumes a readout map returning zero on zero and coordinate-independent readings on constants. It proves the interval equivalence for the screening rule and the physical implications conditional on the formal field and readout hypotheses. The [parser](../../physics_cas/crossing.py), physical calibration, error model and applicability of linear free equations are independent obligations. For example, projection of correlated tensor errors to independent channel intervals may lose information.

In the [synthetic workflow](../../examples/workflow/crossing.toml), $P$ runs from $1$ to $5$ and $R$ from $2$ to $-1$. These imply $b=2$ and $c=3/2$. Before reading $Q_{xz}$ the pair predicts zero. A reserved band $\operatorname{Im}Q_{xz}\in[3/4,5/4]$ gives $e=3/4$ and $a=0$. There is a genuine free target with these values, e.g. $P=1+4u$, $R=2-3v$, $K=L=-1/2$, $M=0$ at sites 0 and 1. This illustrates a falsifiable consequence on synthetic data.

## 5. No universal finite observation plan without a degree cap

Consider the three fields obtained in succession from

$$
W_1=(X^2+2Y^2)^2,\qquad W_2=W_1-x(u)^2X^4,\qquad
W_3=W_2+y(v)^2Y^4
$$

with both functions varying. The minimum numbers of squares are $1,2,3$. The second field factors as $(X^2+2Y^2-xX^2)(X^2+2Y^2+xX^2)$ and cannot be a repeated square. Its three even coefficients violate the requisite middle relation. The third has $M=4$ and both profiles vary. The three terms themselves give the upper bound using $i x$.

For any finite sets of sampling coordinates and any finite jet order $N$, choose $x$ and $y$ to be products of $(t-t_j)^{N+1}$ over the respective sites, inserting zero as an additional site. They are nonconstant and all three targets agree at the sampled sites through that order. This is a distinction between a universal worst-case protocol and the possibility of rejecting a particular candidate from very few data. See [CrossBlind](../../PhysicsCAS/CrossBlind.lean).

### With degree caps

Fix positive profile degree caps $d_u,d_v$. For each axis take a nonempty set of distinct sites and measure the derivatives of that profile from zero through $n_j$ at site $j$. The constant interior coefficients are known and are held equal in each comparison. Quantify over **all** their possible values and over all profiles within the degree caps, including constant ones. Assume the differential field has square roots and the coordinate parameters vary.

Whether a pair suffices is determined in every such comparison **if and only if**

$$
\sum_{j\in U}(n_j+1)>d_u,\qquad
\sum_{j\in V}(n_j+1)>d_v.
$$

For sufficiency use Hermite uniqueness separately in the two variables. For necessity suppose the second inequality fails. Set $P=1-u$, $K=L=0$, $M=4$. Compare $R_0=4$ with $R_1=4+g(v)$ for $g=\prod_{j\in V}(v-v_j)^{n_j+1}$. Both are within the caps. They agree at every measured derivative. In the previous construction take $x^2=u$ and $y^2=g(v)$. The minimum changes from two to three. Swap axes for the other case. Thus the usual interpolation budget cannot be improved even for this binary decision, in the worst case. The [formal proof](../../PhysicsCAS/CrossResolve.lean) works in a differential field. Extra regularity or restrictions such as globally smooth factors through all zeros require a separate analysis.

## 6. Evidence and scope

```sh
scripts/crossing --replay
scripts/crossing --verify
scripts/kernel PhysicsCAS.Crossing Cross.classification --threads 2
scripts/kernel PhysicsCAS.CrossCartesian Cross.dictionary --threads 2
scripts/kernel PhysicsCAS.CrossTest Cross.test --threads 2
scripts/kernel PhysicsCAS.CrossBlind Cross.blind --threads 2
scripts/kernel PhysicsCAS.CrossResolve Cross.sampling --threads 2
```

The first command reproduces the archived cases and audits [source hashes and receipts](../../reports/crossing/). The second builds the formal modules and checks the generated specializations. The last five commands repeat the named Lean exports and their independent Nanoda checks with the [kernel workflow](../../research/kernel.py). The receipts check terms with their dependency closures. They do not validate a physical reading of the definitions or priority. The [separate product study](plane-products.md) shows which constraints can be recovered by symbolic differentiation, and exactly what the first derivatives miss.
