# A sharp half-power bound for one complex trace-free square

[Formal statement](../../PhysicsCAS/Half.lean) · [Equality test](../../PhysicsCAS/HalfTrace.lean) · [Parameter reconstruction](../../PhysicsCAS/HalfFit.lean) · [CLI guide](../../docs/paramfit.md) · [Small experiments](../../examples/workflow/half.toml)

## Result

Let $Q$ be a complex symmetric trace-free $3\times3$ matrix. Define
$$
C(a,z)=a\left(zz^{\mathsf T}-\frac{z^{\mathsf T}z}{3}I\right),
\qquad P=\|Q\|_F^2,
\qquad d(Q)^2=\min_{a\in\mathbb C,\ z\in\mathbb C^3}\|Q-C(a,z)\|_F^2.
$$
The transpose here is bilinear. The norm is Hermitian. The zero matrix is included by taking $z=0$, so requiring $a\ne0$ makes no difference. A minimizer exists. For unit $z$ the squared norm of $C(1,z)$ is at least $2/3$. Projecting onto its complex span leaves a continuous function of $z$ on a compact sphere.

**Theorem.** For every such $Q$,
$$
d(Q)^2\le P/2.
$$
Equality holds exactly when $Q^\dagger Q=(P/3)I$. Equivalently,
$$
\operatorname{tr}(Q^2)=0,\qquad QQ^\dagger=Q^\dagger Q .
$$

For nonzero inputs the worst relative error in norm is $1/\sqrt2$. At the endpoint every input admits a fit. At 70.71% some inputs still exclude the model. The Lean theorem states the bound by exhibiting a fit, and characterizes when $P/2$ itself is the least attainable squared residual. The compactness argument above is unnecessary for that formulation.

One extremizer is $\operatorname{diag}(1,\omega,\overline\omega)$ with $\omega=e^{2\pi i/3}$. A second example uses only Gaussian integers,
$$
Q_0=\begin{pmatrix}
i&-1&-1-i\\
-1&-i&-1+i\\
-1-i&-1+i&0
\end{pmatrix},\qquad Q_0^\dagger Q_0=4I.
$$
Here $P=12$. The real part is $C(-1,(1,1,1))$ and its squared error is 6. [Lean checks this witness](../../PhysicsCAS/HalfTrace.lean) including optimality against all complex competitors.

[A follow-up](scalar-envelope.md) determines all possible best squared errors for fixed $P$ and $m=\operatorname{tr}(Q^2)$. The upper endpoint is $P/2-|m|/4$ and the lower endpoint is always zero for consistent readings.

## Interpretation and prior work

A motivation is the [Weyl double copy of Luna et al., equation (3.11)](https://arxiv.org/pdf/1810.08183#page=7). Use the pointwise representation $Q=E+iH$ with real symmetric electric and magnetic parts of the Weyl tensor measured in one frame. A change of orientation can conjugate this convention. The test concerns one repeated factor at a time. The metric depends on the observer. Allowing an arbitrary sum, distinct factors or a varying observer changes the question. In particular, compatibility supplies no evolution equations for the vector, scalar coefficient or geometry.

For this representation the commutator is $-2i[E,H]$. Its vanishing is the standard criterion for a Weyl principal observer by [Wylleman, Costa and Natário, Definition 5.1](https://arxiv.org/pdf/2007.15384#page=15). The other equality condition forces $\operatorname{tr} E^2=\operatorname{tr} H^2$ and $\operatorname{tr}(EH)=0$. For a nonzero worst case, simultaneous real orthogonal diagonalization gives three eigenvalues of the same modulus with zero sum. They form a rotated equilateral triangle. Scaling, a global phase and a real change of orthonormal axes therefore account for all such cases. The matrix equalities are formalized. The observer interpretation and this diagonal description use the stated dictionary.

The model's [projected Veronese geometry and seven cubic generators](https://link.springer.com/article/10.1007/s13348-024-00444-w) are established mathematics. Our [preceding note](nearest-copy.md) gives the coordinate change, the exact membership test and a distance calculation for a family with an aligned wave. Its maximum relative error is about 56.098%. The present theorem addresses the whole ambient space. [Owen](https://arxiv.org/abs/1004.3768) studies principal null directions, and [Gasperin and Williams](https://arxiv.org/abs/2509.08021) study an invariant on initial data. The comparison here minimizes a local component norm. We have not established priority for the sharp constant, the equality criterion or the proof. We report a proved mathematical result for a restricted model. No empirical discovery or derivation of a common force law is claimed.

**Link to the collapse tests.** Under the scalar convention $K_{\rm curv}+iP_{\rm curv}=8\operatorname{tr}(Q^2)$ used in the [earlier note](nearest-copy.md#5-a-separate-test-when-only-the-quadratic-invariant-is-accessible), any nonzero scalar hit implies strictly better than half power. This includes the nonzero level hits studied in the [December example](december-curvature.md), conditional on identifying the scalar with the tensor. This pointwise implication does not supply an observer field, a fixed improvement margin or a Maxwell solution along an orbit.

## A three-phase determinant identity

Write $D=\det Q$, $\mu=\operatorname{tr}(\operatorname{adj}(Q)Q^\dagger)=\operatorname{tr}(Q^2Q^\dagger)$, and put
$$
B=PI-QQ^\dagger-Q^\dagger Q,\quad
V=\|B-(P/3)I\|_F^2,\quad
M(c)=B+|c|^2 I-\overline c Q-cQ^\dagger.
$$
Thus $\operatorname{tr} B=P$. For every trace-free $Q$, even without symmetry, we have
$$
\frac13\sum_{u^3=1}\det M(uc)
=|c^3-D|^2-|\mu|^2-\tfrac32|c|^2 V. \tag{1}
$$

Here is a derivation. Set $L(X,Y)=\operatorname{adj}(X+Y)-\operatorname{adj} X-\operatorname{adj} Y$ and $m(X,Y)=\operatorname{tr}(\operatorname{adj} X\, Y)$. The identity
$$
\det L(X,Y)=m(X,Y)m(Y,X)-\det X\det Y
$$
follows by expanding the determinant of $\operatorname{adj}(X+Y)-\operatorname{adj}(X-Y)=2L(X,Y)$. See [HalfMixed](../../PhysicsCAS/HalfMixed.lean). For traceless inputs $L(X,Y)=XY+YX-\operatorname{tr}(XY)I$. Taking $X=Q,\ Y=Q^\dagger$ gives $L=-B$ and $\det B=|D|^2-|\mu|^2$.

Put $t=|c|^2$ and $G=B+tI$. Expand $\det(G+aQ+bQ^\dagger)$ at $a=-\overline{uc},\ b=-uc$. Averaging over the cube roots kills every nonconstant harmonic except $\pm3$. The surviving terms are
$$
\det G-t\operatorname{tr}(BG)-\overline c^{\,3}D-c^3\overline D.
$$
The first two combine to $\det B+t^3-\tfrac32 tV$ by the characteristic polynomial of $B$. This proves (1). See [HalfAverage](../../PhysicsCAS/HalfAverage.lean), [HalfSpread](../../PhysicsCAS/HalfSpread.lean) and [HalfTest](../../PhysicsCAS/HalfTest.lean).

## From determinants to an attainable fit

Take a cube root $c^3=D$. The right hand side of (1) is nonpositive. At least one $M(uc)$ fails to be positive definite. Rename that shift $c$ and put $A=Q+(c/2)I$. Then
$$
M(c)=(P+\tfrac32 |c|^2)I-A^\dagger A-AA^\dagger .
$$
We can find $x\ne0$ with
$$
\|Ax\|^2\ge(P/2+\tfrac34|c|^2)\|x\|^2.
$$
Indeed, a witness against positive definiteness supplies this inequality for one of $A$ and $A^\dagger$, and symmetry lets us conjugate $x$ in the latter case.

For a complex symmetric $A$ and unit $x$, some unit $v$ satisfies $|v^\mathsf{T}Av|\ge\|Ax\|$. For $Ax\ne0$ take $y=\overline{Ax}/\|Ax\|$. The two quadratic forms at $x+y$ and $x-y$ differ by $4\|Ax\|$. Their squared argument norms sum to 4. The triangle inequality gives the claim after normalizing a nonzero argument. For $Ax=0$ it is immediate.

Orthogonal projection of $A$ onto the complex line spanned by $\overline v\,\overline v^\mathsf{T}$ saves at least $\|Ax\|^2$ for unit $x$. The squared norm of $A$ is $P+3|c|^2/4$. Projecting both matrices onto the trace-free subspace can only decrease the residual. The result is $Q$ and a feasible $C(a,z)$ with squared error at most $P/2$. See [HalfVector](../../PhysicsCAS/HalfVector.lean), [HalfProject](../../PhysicsCAS/HalfProject.lean) and [HalfCover](../../PhysicsCAS/HalfCover.lean).

## Characterizing equality

If no fit improves on $P/2$, the same projection argument forces $M(c)$ to be positive semidefinite at every $c$. Hence (1) is always nonnegative. When $D\ne0$, a cube root forces $V=0$. When $D=0$, take a nonzero $c$ with $|c|^4<3V/2$ if $V>0$. Equation (1) gives a contradiction.

The following trace identity gives two independent tests for the vanishing of $V$,
$$
3V=2|\operatorname{tr}(Q^2)|^2+\|QQ^\dagger-Q^\dagger Q\|_F^2. \tag{2}
$$
For traceless $X,Y$, polarize $\operatorname{tr} X^4=(\operatorname{tr} X^2)^2/2$ at $X\pm Y$. The result is
$$
4\operatorname{tr}(X^2Y^2)+2\operatorname{tr}(XYXY)
=\operatorname{tr}(X^2)\operatorname{tr}(Y^2)+2(\operatorname{tr}(XY))^2.
$$
Substitution of $Q,Q^\dagger$ gives (2). Now $V=0$ implies that $Q$ is normal and $QQ^\dagger+Q^\dagger Q=(2P/3)I$. Thus $Q^\dagger Q=(P/3)I$.

Conversely, this last condition gives $|v^\mathsf T Qv|^2\le (P/3)\|v\|^4$. The squared norm of $C(1,v)$ is $\|v\|^4-|v^\mathsf T v|^2/3\ge 2\|v\|^4/3$. Since $Q$ is trace-free, projection onto any such line can save at most $P/2$. This proves equality, including the zero input. [HalfRigid](../../PhysicsCAS/HalfRigid.lean) also gives a proof using adjugates. [HalfExact](../../PhysicsCAS/HalfExact.lean) checks the converse and [HalfTrace](../../PhysicsCAS/HalfTrace.lean) checks (2) and both directions of the scalar and commutation test.

## Can the system reconstruct the threshold?

This is a retrospective experiment. We chose the determinant family, the features, the orders of rotation and the criterion of sparsity after obtaining (1). We then tested what the generic solver can recover from just the resulting rational tables. The search itself has no tensor-specific rules.

Introduce a real parameter $k$ and $M_k(c)=M(c)+(1-2k)PI$. For each order $m$ we average $\det M_k(uc)$ over $u^m=1$. The harmonics lie in $[-3,3]$, so all orders $m\ge4$ have the same average. The [generator](../half_data.py) extracts the Laurent coefficients by the determinant expansion. It supplies rows of features and right hand sides that are cubic polynomials in $k$.

The nine features in order are
$$
t^3,\quad |D|^2,\quad\Re(D\overline c^{\,3}),\quad|\mu|^2,\quad tV,\quad
P^3,\quad PV,\quad tP^2,\quad t^2P.
$$
We also try just the first five and a smaller set replacing the first three by $|c^3-D|^2$. The wide table uses 12 rows. The smaller tables use the first eight. Each has full column rank. The [workflow](../../examples/workflow/half.toml) records all twelve fits and six calibration and threshold checks.

| Features | Orders 1 and 2 | Order 3 | Order 4 or higher |
| --- | --- | --- | --- |
| Nine | Inconsistent | All $k$, minimum support 5 at $1/2$ | All $k$, minimum support 4 at $1/2$ |
| First five | Inconsistent | Only $1/2$ | Only $1/2$ |
| Three grouped | Inconsistent | Only $1/2$ | Inconsistent |

For order three the fitted coefficients begin with $(1,1,-2,-1,-3/2)$. For order four the third coefficient vanishes. The last four coefficients for both orders are
$$
\left(\frac{(1-2k)(12k^2-18k+7)}3,\ \frac{2k-1}2,\quad
2(2k-1)(3k-2),\ -3(2k-1)\right).
$$
They vanish together exactly at $k=1/2$. See the [three-phase](../../examples/half/wide3.lean) and [four-phase](../../examples/half/wide4.lean) Lean certificates for the finite tables including their minimum supports. The first [grouped solution](../../reports/half/square3.json) retains the square and has weights $(1,-1,-3/2)$.

**Universal check.** [HalfFit](../../PhysicsCAS/HalfFit.lean) proves the two recovered formulas for all complex trace-free matrices and all real $k$. In the derivation of (1) replace $G$ by $B+(t+s)I$ with $s=(1-2k)P$. This adds
$$
s(P^2/3-V/2+Pt+3t^2)+s^2(P+3t)+s^3.
$$
The new three-phase average being nonpositive is sufficient for a fit with squared residual $\le kP$ for symmetric inputs. The four-phase identity has fewer terms but loses the phase needed to cancel $D$. At the diagonal extremizer with $k=1/2$ its value is $|c|^6+1$, strictly positive for every shift. Shorter formulas can be worse as proof tools.

**What the generic certificates mean.** [Paramfit](../../physics_cas/paramfit.py) eliminates $w$ from $Aw=b(k)$ with a constant rational matrix. A nonsingular pivot block gives a generalized inverse $J$. Take the monic gcd $g$ of the entries of $(I-AJ)b$, with $g=0$ for the zero vector. Bézout and exact division produce
$$
b-Ax=gz,\quad y^\mathsf T A=0,\quad y^\mathsf T b=g.
$$
These witnesses establish solvability if and only if $g(k)=0$ over the reals. The [Lean generator](../../physics_cas/paramfit_lean.py) proves the equivalence and pivot relations. Classification of real roots uses SymPy. When the weights are unique at all $k$, irreducible factors with real roots give the exceptional supports. A separate generated theorem proves the minimum when constant nonzero weights already fill it and a linear weight singles out the unique point. This covers both wide fits here.

**Independent controls.** [The tests](../half_checks.py) recompute 576 averages using a cofactor expansion and direct phase evaluation at four rational probe values for 36 pairs. For order three, freeze $t$ and evaluate the determinant at the linear terms of $(-1+ix)c/2$. Its even part is affine in $x^2$, so $x=0,\pm1$ determine its value at $x^2=3$. The 32 fresh pairs feed all predictions. The other four pairs are extra tests for the smaller fits. All [364 held-out predictions](../../reports/half/controls.json) agree. On the $3^{10}$ grid of independent real and imaginary components in $\{-1,0,1\}$, exactly 2,080 nonzero inputs have vanishing quadratic trace and 1,448 are normal. The intersection contains 96 matrices, all with $P=12$. The grid is a regression test. The proof is independent of it.

## Reproduction

From a trusted checkout after [setup](../../README.md) run

```sh
scripts/lake build PhysicsCAS.HalfFit
scripts/half --replay
scripts/half --verify
uv run --locked python -m unittest tests.test_paramfit tests.test_half
```

The replay compares computed outputs and certificate sources byte for byte and checks the archived kernel records against local sources. The verify mode checks all 18 generated examples with Lean and refreshes the example outputs. For a separate kernel run with Lean 4.37.1, `leanexport` and `nanoda_bin` on the project path, use

```sh
scripts/kernel PhysicsCAS.Half CopyBound.Half.universal --json build/half/kernel.json
scripts/kernel PhysicsCAS.HalfTrace CopyBound.Half.trace_certificate --json build/half/split.json
scripts/kernel PhysicsCAS.HalfFit CopyBound.Half.fit_certificate --json build/half/fit.json
```

[The uniform theorem](../../reports/half/kernel.json), [trace test](../../reports/half/split.json) and [generalized formulas](../../reports/half/fit.json) each have a recorded stream accepted by Nanoda. The runner checks the final theorem name and the Lean axiom list, then records the source hashes and the digest of the stream without retaining its raw bytes. These are observations of specific runs. Exact serialization can vary. There is no separate challenge statement comparison or process isolation here.
