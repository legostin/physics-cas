# How far is a curvature tensor from one trace-free square?

[Русское руководство](../../docs/copies.md) · [Interactive figure](../../examples/copies/distance.html) · [Certificates](../../examples/copies/) · [Collapse experiment](december-curvature.md)

**Question.** Suppose a pointwise curvature measurement has a repeated eigenvalue. Can it come from one symmetric square? How much would we have to change the actual components to make the answer yes?

**Result.** For an axial background plus an aligned null contribution we find an attained minimum over *all* trace-free complex symmetric squares in a fixed frame. The optimal branch switches at a particular ratio of amplitudes. The largest relative error in this family is strictly between 0.56097941 and 0.56097942. The exact membership question is independent of the frame. A ball in the Frobenius norm is frame dependent.

This is a mathematical result for a specified algebraic model. Material below distinguishes recovery of known structure, the distance calculation and a conditional consequence of an external collapse theorem. No observational data enter these calculations.

[The follow-up](half-power.md) proves the sharp uniform relative error $1/\sqrt2$ over **all** complex symmetric trace-free inputs, with a complete equality criterion. The smaller number above applies to the aligned-wave family.

## 1. Physical motivation and established results

Use a complex symmetric trace-free $3\times3$ matrix $Q=E+iH$. In the pointwise interpretation, $E,H$ are electric and magnetic parts of the Weyl tensor in an observer's spatial frame. Complex conjugation accommodates the opposite orientation convention. Compare [Wylleman, Costa and Natário, equations (64)–(68)](https://arxiv.org/pdf/2007.15384#page=15) for the standard invariants and minimal polynomials. The repeated-root scalar test cannot separate Petrov D from II, or N and O from III. This ambiguity is classical.

Define
$$
C(a,z)=a S(z),\quad S(z)=zz^\mathsf T-\tfrac13 (z^\mathsf Tz)\mathbf1,\qquad
a\in\mathbb C,\ z\in\mathbb C^3.
$$

Transposition in this product is bilinear. Distances use a Hermitian product. The model asks for **one** factor repeated twice, up to a complex scalar. It is motivated by the spinor square in the [Weyl double copy of Luna et al., equation (3.11)](https://arxiv.org/pdf/1810.08183#page=7). The mathematical input to Lean is the matrix ansatz. A spinor-to-matrix dictionary, the dynamics of a putative Maxwell field, sources and a background spacetime are outside the proof. Failure of this test leaves mixed products and sums open.

**Prior work on distance.** [Owen](https://arxiv.org/abs/1004.3768) compares principal null directions in a specified frame. [Gasperin and Williams](https://arxiv.org/abs/2509.08021) construct an invariant on appropriate initial data. Here both the input and the loss are local, and the loss is the component-wise Frobenius norm. The closed minimum and the sharp signal bound below are candidates for further comparison. We make no priority claim.

## 2. Elimination and an exact witness

Let $I=\mathrm{tr}\,Q^2$, $J=\mathrm{tr}\,Q^3$. On the model, $p=a(z^\mathsf Tz)/3$ gives $I=6p^2$ and $J=6p^3$. Hence $I^3=6J^2$. Compute $p=J/I$ for $I\ne0$ and put $p=0$ otherwise. The precise membership test is
$$
\operatorname{rank}(Q+p\mathbf1)\le1.
$$
Indeed $Q+p\mathbf1=azz^\mathsf T$ for a copy. Conversely, if $A=Q+p\mathbf1$ passes and $A_{kk}\ne0$, choose $z=A_{\bullet k}$ and $a=1/A_{kk}$. Symmetry and the minors reproduce $A$. Taking the trace gives the shift. When all diagonal entries vanish, the principal minors force every off-diagonal entry to vanish. The zero tensor is included. See [CopyTensor](../../PhysicsCAS/CopyTensor.lean) and [CopyPivot](../../PhysicsCAS/CopyPivot.lean).

### What the machine learned

Use $(x,y,u,v,w)=(Q_{00},Q_{11},Q_{01},Q_{02},Q_{12})$. [The search](../../physics_cas/copy_discover.py) takes the five quadratic entries of $S(z)$ and expands all monomials through degree three, including constants. Over $\mathbb C$ any coefficient $a$ can be absorbed into $z$. The coefficient matrices have ranks $6/6,21/21,49/56$ in cumulative degrees one through three. The [seven independent relations](../../reports/copies/laws.json) include
$$
u^2w-uv(x+2y)-v^2w=0.
$$

A vanishing test on the parameterization alone would give necessity. We also obtain sufficiency. Form $D(Q)=Q^2-I\mathbf1/3$. The ten coordinate minors of $Q\wedge D(Q)$ span the same space as the seven returned cubics. Exact change-of-basis matrices work both ways. The generated [Lean theorem](../../examples/copies/laws.lean) certifies the polynomial identities and their equivalence to existence of $a,z$.

To see the converse without dividing by $I$, take $Q\ne0$ and write $D(Q)=rQ$ using a nonzero entry. Then $J=rI$. Comparing $Q^3$ from this relation and the trace-free Cayley–Hamilton equation gives $(r^2-I/6)Q=0$. The adjugate of $Q+r\mathbf1$ vanishes. This also handles the nilpotent case. The corresponding [formal proof](../../PhysicsCAS/CopyCubic.lean) uses coordinate identities.

**Known geometry.** This is a recovery of the projected Veronese surface. The [parameterization and seven cubic generators in *Convex hulls of surfaces in fourspace*](https://link.springer.com/article/10.1007/s13348-024-00444-w) can be compared directly. Substitute $t_0=z_0+i z_1,\ t_1=2z_2,\ t_2=-z_0+i z_1$ into their map. Its coordinates become
$$
(x-y+2iu,\,-4(v+iw),\,-6(x+y),\,4(v-iw),\,x-y-2iu),
$$
an invertible linear recombination. Our certificate establishes a set-theoretic membership equivalence. It does not assert a new theorem on generation of ideals.

### Negative controls

All real and imaginary parts of the five independent entries run through $\{-1,0,1\}$. Of 59,049 matrices, 89 fit, 58,256 fail the scalar test and **704 pass the scalar test but do not fit**. The last group splits into 432 with $I=0$ and 272 with $I\ne0$. There were no disagreements between the recovered cubics and the minor test. Counts apply to this grid alone. [Code](../copies_checks.py) and [report](../../reports/copies/controls.json).

## 3. An exact impostor at every order

With $v=(0,1,i)^\mathsf T$, put
$$
Q(d,n)=d\,\mathrm{diag}(2,-1,-1)+nvv^\mathsf T,\qquad d,n\in\mathbb C.
$$
The second summand squares to zero and the background acts by $-d$ on its image. For every positive integer $j$,
$$
\mathrm{tr}\,Q(d,n)^j=(2d)^j+2(-d)^j .
$$
When $dn\ne0$ the shifted matrix has rank two. [CopyWave](../../PhysicsCAS/CopyWave.lean) proves the all-orders identity, exact membership iff $dn=0$, and a decomposition into two squares, $C(3d,e_0)+C(n,v)$. Thus even an unlimited list of these traces cannot detect the second term. This says nothing about contractions including derivatives or the Hermitian norm.

## 4. Optimal approximation in one observer frame

Set $D=|d|>0$, $N=|n|>0$. For $dn=0$ the minimum is zero. Use $\langle A,B\rangle=\mathrm{tr}(A^\dagger B)$ and $\|A\|_F^2=\langle A,A\rangle$. Let $r\in(0,1)$ be the unique root of
$$
3D(r^4-1)+2Nr(1+3r^2)=0.
$$
The polynomial is strictly increasing on $[0,1]$ and changes sign. Write $W=3+2r^2+3r^4$. Then
$$
\begin{aligned}
\min_{a,z}\|Q-C(a,z)\|_F^2
 &=6D^2+4N^2-\max\left(6D^2,\frac{12(Dr+N)^2}{W}\right)\\
 &=\min\left(4N^2,\frac{9D^2 r^2(r^4+6r^2+1)}{(1+3r^2)^2}\right).
\end{aligned}
$$

**Why no tilted mixture improves it.** For a nonzero vector $z$, the best coefficient is an orthogonal projection onto the line through $S(z)$. The reduction in squared error is $|\langle Q,S(z)\rangle|^2/\|S(z)\|_F^2$. Put $x=|z_0|^2$, $p=|z_1-i z_2|$, $q=|z_1+i z_2|$ and $C=Dpq+Np^2$. Direct expansion and the triangle inequality give
$$
|\langle Q,S(z)\rangle|\le 2Dx+C,\qquad
\|S(z)\|_F^2\ge(x+(p^2+q^2)/2)^2-(x+pq)^2/3.
$$

Let $T=12(Dr+N)^2/W$, $U=\max(6D^2,T)$, $R=3p^4+2p^2q^2+3q^4$ and $H=p^2+q^2-2pq/3$. The transverse bound follows from
$$
TR-12C^2=(q-rp)^2\left(3T(q+rp)^2+[(2+6r^2)T-12D^2]p^2\right).
$$
The bracketed coefficient is nonnegative since $Tr(1+3r^2)=6D(Dr+N)$. The mixed term follows from
$$
(UH)^2-(4DC)^2=
\tfrac13 U^2(p-q)^4+\tfrac29 U(UR-12C^2)+\tfrac83 C^2(U-6D^2)\ge0.
$$
Comparing the constant, linear and quadratic terms in $x$ bounds the reduction by $U$. This argument includes directions with $p=0$. See [CopyEnvelope](../../PhysicsCAS/CopyEnvelope.lean) and [CopyFrobenius](../../PhysicsCAS/CopyFrobenius.lean).

**Attainment.** The axial competitor is $Q(d,0)$. For the other competitor let $\phi(c)=c/|c|$, set $s=-r\phi(d)\overline{\phi(n)}$ and take
$$
z=(0,(1+s)/2,i(1-s)/2)^\mathsf T,\qquad
a=12(Dr+N)\phi(n)/W.
$$
The two reductions in the maximum are attained exactly. See [CopyAttain](../../PhysicsCAS/CopyAttain.lean). A separate [direction check](../../reports/copies/controls.json) computes the optimal complex coefficient for each of 728 nonzero Gaussian-integer vectors per example. All 5,096 squared residuals obey the corresponding certified lower bounds. The proof covers all complex directions, including those missed by that check.

### The branch and the sharp maximum

The axial competitor is optimal iff
$$
27D^2(D^2-N^2)^2-8N^6\ge0 .
$$
For the unique positive $t$ with $6t^6+3t^4=1$, put $\kappa=3t^3$. Equivalently, the axial branch holds up to $N/D=\kappa$. Beyond it the transverse cost divided by $D^2$ decreases, since $r$ decreases and the function $9x(x^2+6x+1)/(1+3x)^2$ increases for $x\ge0$. On the axial branch the relative error increases. Hence the maximum of the relative **norm** error occurs precisely at the switch. [CopySwitch](../../PhysicsCAS/CopySwitch.lean) and [CopyPeak](../../PhysicsCAS/CopyPeak.lean) certify
$$
0.82994921<\kappa<0.82994922,\qquad
0.56097941<\frac{2\kappa}{\sqrt{6+4\kappa^2}}<0.56097942.
$$

![Frame-dependent distance](../../reports/copies/distance.svg)

For $b>0$ take $c=(b+b^{-1})/2$, $s=(b-b^{-1})/2$. The complex orthogonal matrix with first entry 1 and lower block $\left(\begin{smallmatrix}c&-is\\ is&c\end{smallmatrix}\right)$ has determinant 1. Its congruence sends $n$ to $b^2 n$ and fixes $d$. [CopyBoost](../../PhysicsCAS/CopyBoost.lean) and `peak_frame` show that every mixed member reaches the peak under such a change. The relative discrepancy can also approach zero. Holding a round Frobenius error ball fixed in each frame amounts to choosing different uncertainty models. This maximum concerns the stated family. It is **not** a universal bound for arbitrary $Q$.

**Rational decisions.** For $A=D^2,B=N^2$ use $x=r^2$ and bracket the zero of
$$
4Bx(1+3x)^2-9A(1-x^2)^2 .
$$
This function is strictly increasing on $[0,1]$. [CopyWindow](../../PhysicsCAS/CopyWindow.lean) converts endpoint signs into a universal lower bound and an existential upper bound. The generated proof can therefore exclude *all* squares or certify that at least one fits the stated budget. [The low precision run](../../examples/copies/coarse.lean) certifies only a bracket. With $D=1,N=10/3$ one has $x=1/9$ and an [exact minimum](../../examples/copies/contact.lean) of $17/18$ in squared units. The [nearby rejection](../../examples/copies/just_below.lean) uses an exact finite decimal below it.

## 5. A separate test when only the quadratic invariant is accessible

Use the convention $f=K+iP=8\,\mathrm{tr}\,Q^2$. This convention is an explicit identification for the physical interpretation. The formal collapse result below quantifies over decompositions satisfying the stated scalar equality. It does not construct a tetrad.

A single copy implies $8I=(16/3)a^2(z^\mathsf Tz)^2$. Fix a unit phase $w$ and write $(16/3)a^2=w g^2$ with $g\ge0$. Consider a target $f=-ws^2$ with $s>0$ and an allowed relative error $0\le\rho\le1$ on **this scalar**. For the unique $r\in[0,1]$ satisfying
$$
\rho^2=(1+r^2)(1-r^2)^2
$$
the sharp necessary bound for every scalar fit is
$$
g\min(\|\Re z\|^2,\|\Im z\|^2)\ \ge\ s\,r(1+r^2)/4.
$$
There is no assumption that $g$ is constant over time.

**Argument.** Let $u=g\|\Re z\|^2$, $v=g\|\Im z\|^2$, $c=g\,\Re z\cdot\Im z$, $x=u-v$, and $q=\sqrt{x^2+4c^2}$. Cauchy–Schwarz gives $q\le u+v$. The squared loss equals $(s^2-q^2)^2+4s^2 x^2$. With $L=s\,r(1+r^2)/4$ one has
$$
(s^2-q^2)^2+4s^2(q-2L)^2-\rho^2s^4=
(q-rs)^2((q+rs)^2+2r^2s^2+2s^2).
$$
This first excludes $q<2L$ by comparing at $q=2L\le s$, then gives $|x|\le q-2L$. Therefore $2\min(u,v)\ge2L$. Parallel real and imaginary vectors with $u=rs-L$ and $v=L$ attain it. See [CopyBound](../../PhysicsCAS/CopyBound.lean), [CopySharp](../../PhysicsCAS/CopySharp.lean) and [CopyRay](../../PhysicsCAS/CopyRay.lean).

The phase restriction matters. If $w$ can vary freely at each nonzero sample, set $w=f/|f|$, $g=1$ and $z=(|f|^{1/4},0,0)$. The scalar now fits exactly with zero imaginary part. The bound also vanishes at 100% error.

### Conditional consequence on the collapse example

The [previous extension](december-curvature.md) supplies exact level triggers on both timelike and null geodesics in the selected solutions. For each fixed phase the scalar hits $-ws^2$ arbitrarily late with $t^2s^2$ arbitrarily large. For each fixed $\rho<1$ and any threshold, there are therefore individual times when **every** representation meeting that scalar tolerance and phase constraint must have both
$$
t^2(g\|\Re z\|^2)^2,\qquad t^2(g\|\Im z\|^2)^2
$$
above the threshold. The times may depend on $w$. There is no assertion that a fit exists along the orbit. The statement is about arbitrarily late samples, not a limit at all times.

A different consequence needs no square hypothesis. At events with $K=0$ and $P\ne0$, any Gram data satisfying $K+iP=8(u-v+2ic)$ obey $u=v\ge|P|/16$. On the selected orbits $t^2 u$ is arbitrarily large at such events. [CopySignal](../../PhysicsCAS/CopySignal.lean) proves both implications from triggers.

The [import into the external theorem](../december/CurvatureFields.lean) is `PhysicsCAS.December.collapseTests`. The [streamed run](../../reports/december/stream-fields.json) compiled the local modules under the upstream compiler, checked the printed axiom list and passed a fresh single-target export to Nanoda. This final extension had no independent Comparator challenge or Landrun isolation. The parent [curvature sampling result](../../reports/december/extension-curvature.json) has a separate compared statement. See [replay instructions](december-replay.md).

## Reproduction and scope

```sh
scripts/lake build PhysicsCAS.Copies
scripts/copies --replay
scripts/copies --verify
uv run --locked python -m research.december.stream fields --audit
```

The small replay verifies local computations and certificate text. The second command with `--verify` invokes Lean for the generated examples. The final command checks metadata and source hashes. Rechecking the full external proof requires the dedicated environment described above. None of these operations by itself establishes physical validity or novelty.

What remains open here is whether a candidate that passes the pointwise test also satisfies a consistent common field evolution, with sources and boundary conditions. Those extra constraints would be essential for any claim linking interactions.
