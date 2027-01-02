# What do power and the quadratic trace determine about a Weyl square?

[Theorem](../../PhysicsCAS/Gain.lean) · [Intervals](../../PhysicsCAS/GainBox.lean) · [Interactive example](../../examples/gain/range.html) · [CLI](../../docs/gain.md) · [Replay](../../scripts/gain)

## Question and answer

Suppose that a fixed observer retains two summaries of a complex symmetric trace-free $3\times 3$ matrix $Q$,
$$
P=\|Q\|_F^2,\qquad m=\operatorname{tr}(Q^2)\in\mathbb C .
$$
The first uses the Hermitian norm. The second is bilinear. Put $S=|m|$ and define
$$
C(a,z)=a\left(zz^{\mathsf T}-\tfrac13(z^{\mathsf T}z)I\right),\qquad
D(Q)=\min_{a\in\mathbb C,\ z\in\mathbb C^3}\|Q-C(a,z)\|_F^2 .
$$
What values of the **minimum** can tensors with the same readings have?

**Theorem.** There is no tensor when $P<S$. In all other cases the set of values is exactly
$$
\boxed{\quad [0,\ P/2-S/4]\quad}.
$$
Both endpoints and every interior value occur even when the phase of $m$ is specified. This includes $P=S=0$. [Gain.overlap](../../PhysicsCAS/Gain.lean) asserts the upper bound, attainment, the entire range and the exact existential tests for passing and failing a given tolerance.

For $P>0$ the highest possible relative error in norm is $\sqrt{1/2-S/(4P)}$. It runs from $1/\sqrt{2}$ at $S=0$ to $1/2$ at $S=P$. The [uniform bound](half-power.md) gives the largest of these values without any readings. For $S>0$ a fixed $m$ alone gives a strict improvement for each finite $P$, but no uniform margin as $P$ grows.

**Consequence.** A consistent reading always admits an exactly fitting tensor. Below the upper endpoint it also admits a tensor failing the tolerance. At the endpoint every tensor passes. This distinction matters when deciding whether to measure more components.

## Two exact examples that lose the same information

Take
$$
Q_1=\begin{pmatrix}3&2i&0\\2i&-2&0\\0&0&-1\end{pmatrix},
\qquad
Q_2=\begin{pmatrix}2&0&0\\0&1&2i\\0&2i&-3\end{pmatrix}.
$$
They have $P=22$, $m=6$ and even $\operatorname{tr}(Q^3)=6$. Their common characteristic polynomial is $(t-2)(t+1)^2$, so all power traces agree. Yet $Q_1=C(1,(2,i,0))$ while the bottom $2\times2$ block of $Q_2+I$ is nonzero with square zero. The eigenvalue $-1$ of $Q_2$ is defective. A single square with nonzero $m$ would have a two-dimensional eigenspace there. The [full test for the first](../../examples/gain/complete.lean) and [for the second](../../examples/gain/wave.lean) gives opposite answers. [Keeping only the readings](../../examples/workflow/gain.toml) makes the two reports identical.

## Proof of the upper bound

For a unit vector $v$, let $h=v^\dagger Qv$. The [projection argument](half-power.md#from-determinants-to-an-attainable-fit) applied to $Q+(h/2)I$ gives
$$
D(Q)\le P+\tfrac34|h|^2-\|(Q+(h/2)I)v\|^2
=P-\|Qv\|^2-\tfrac12|h|^2 .
$$
See [GainBound](../../PhysicsCAS/GainBound.lean). Thus it suffices to find a unit vector with
$$
R(v)=8\|Qv\|^2+4|v^\dagger Qv|^2-4P-2S\ge0. \tag{1}
$$

### Choose real axes

A unit phase makes $m$ real and nonnegative. With $Q=E+iH$, this means $\operatorname{tr}(EH)=0$ and $\|E\|_F^2\ge\|H\|_F^2$. For $Q\ne0$, diagonalize the real part by a real orthogonal transformation, put an eigenvalue of largest absolute value first, rescale it to 1 and order the other two. Homogeneity preserves (1). The trace conditions then give
$$
E=\operatorname{diag}(1,-(1+s)/2,-(1-s)/2),\qquad
H=\begin{pmatrix}
-rs&c&b\\ c&r(s-3)/2&a\\ b&a&r(s+3)/2
\end{pmatrix},\qquad 0\le s\le1 .
$$
Indeed the last two real eigenvalues must both be nonpositive and the imaginary diagonal is orthogonal to the real diagonal and to $(1,1,1)$. Put $W=1-3r^2$, $L_0=1-s^2$, $A=3W L_0/4$ and $B=b^2+c^2$. Here
$$
S=W(3+s^2)/2-2(a^2+B)\ge0,
$$
so $0\le W\le1$. [Changes of coordinates](../../PhysicsCAS/GainChange.lean), [real spectral theorem and ordering](../../PhysicsCAS/GainAxes.lean) and [normalization](../../PhysicsCAS/GainNormal.lean) include the zero and degenerate cases.

### One axis or its transverse plane

On the first coordinate vector $R=4(A+B-a^2)$. If this is negative, then $a^2>A+B$. Use $v=(0,u,w)$ with $u$ real and $u^2+|w|^2=1$. Set
$$
L=u^2-|w|^2,\quad X=2u\operatorname{Re}w,\quad Y=2u\operatorname{Im}w .
$$
Every point of $L^2+X^2+Y^2=1$ with $L\ge0$ is obtained by taking $u=\sqrt{(1+L)/2}$ and $w=(X+iY)/(2u)$. Direct expansion gives
$$
\begin{aligned}
R={}&-6+9r^2-s^2+4a^2+(6Ws+4(c^2-b^2))L\\
 &+(12rsa+8bc)X+8saY+s^2L^2+(-3rL+2aX)^2.
\end{aligned}
$$
Since $(c^2-b^2)L+2bcX\ge-B$, it suffices that
$$
M(L,p,t)=-3-(1+3W)s^2+6WsL+12rsp+8st+s^2L^2+(-3rL+2p)^2
$$
be nonnegative at $p=aX$, $t=aY$. See [GainFrame](../../PhysicsCAS/GainFrame.lean).

### A bounded quadratic root

Put $y=3s/(3+s^2)$. Choose $q$ with $rq\ge0$, $(3+s^2)q^2\le9$ and
$$
f(q)=(1-3r^2s^2)q^2+6rsq+4Wy^2-3=0 .
$$
Such a root exists. At zero, $4y^2\le3$ gives $f(0)\le0$. Take $z$ with $(3+s^2)z^2=9$ and $rz\ge0$. We have $0\le rsz\le1$ and $4y^2\ge s^2z^2$. Thus $6rsz\ge6r^2s^2z^2$ and $f(z)\ge (1+s^2)z^2-3\ge0$. Apply continuity on the segment from 0 to $z$. See [GainRoot](../../PhysicsCAS/GainRoot.lean).

Take $L=s+rL_0q$, $p=-WL_0q/2$, $T=yWL_0$. The quadratic equation gives
$$
1-L^2=WL_0(q^2+4y^2)/3,\qquad A(1-L^2)=p^2+T^2 .
$$
Here $L\ge0$. Choose $X=p/a$ and $Y=\sqrt{a^2(1-L^2)-p^2}/a$. Then $aY\ge T$ and the sphere constraint holds. Substitution gives
$$
(3+s^2)M(L,p,T)=\tfrac43 Ws^2 L_0(9-(3+s^2)q^2)\ge0 .
$$
The coefficient of $t$ is nonnegative. This proves (1) and the desired bound. [GainPlane](../../PhysicsCAS/GainPlane.lean) checks the identities and builds this direction.

## Both endpoints and all intermediate values

Symmetry gives $m=\sum_{jk}Q_{jk}^2$, so $S\le P$. Conversely, take $P\ge S$ and a unit complex number $\eta$ with $\eta^2 S=m$. Use the interval and nonnegative quantities
$$
-\sqrt{(P-S)/12}\le t\le\sqrt{S/24},\qquad
b=\max(t,0),\quad c=\max(-t,0),\quad
x=\sqrt{(P+S)/4-3b^2},\quad w=\sqrt{(P-S)/4-3c^2}.
$$
Along the path
$$
Q(t)=\eta\begin{pmatrix}
x+b+ic & iw&0\\ iw&-x+b+ic&0\\0&0&-2b-2ic
\end{pmatrix}
$$
both readings are constant, since $bc=0$. At the right endpoint $w^2=x^2-9b^2$, hence $Q=C(\eta,(\sqrt{x+3b},i\sqrt{x-3b},0))$.

At the left endpoint $Q$ is diagonal. For a trace-free diagonal matrix with entries $\lambda_j$ the exact answer is
$$
D=P-\tfrac32\max_j|\lambda_j|^2 .
$$
Indeed for a unit $z$ the squared norm of $C(1,z)$ is $1-|z^{\mathsf T}z|^2/3\ge2/3$ and the projection numerator is at most $\max_j|\lambda_j|^2$. A coordinate vector attains both bounds. At this endpoint $x^2+c^2\ge4c^2$, giving $D=P/2-S/4$. See [GainDiagonal](../../PhysicsCAS/GainDiagonal.lean) and [GainExtremes](../../PhysicsCAS/GainExtremes.lean).

The single-square set is nonempty and closed by its [cubic description](nearest-copy.md). In finite-dimensional Euclidean space a nearest point exists and the distance to this set is continuous. The intermediate value theorem finishes the argument. See [GainMinimum](../../PhysicsCAS/GainMinimum.lean) and [GainPath](../../PhysicsCAS/GainPath.lean).

## Independent error intervals

For a closed box in $P,\operatorname{Re}m,\operatorname{Im}m$, let $h$ be its largest power, $m_*$ the point in the trace rectangle nearest zero, and $q=|m_*|^2$. A tensor exists exactly when $h\ge0$ and $h^2\ge q$. In that case the single pair $(h,m_*)$ already realizes the full range in the box, $[0,h/2-\sqrt q/4]$.

Use a nonnegative squared budget $u+kP$, where $u,k\ge0$. At least one input fails precisely when the box is consistent and
$$
r=2h-4(u+kh)>0,\qquad r^2>q .
$$
For $k\ge1/2$ there can be no failure. Otherwise increasing $P$ increases the gap, so this same corner is decisive. The sign test before squaring keeps exact boundary cases. [GainBox](../../PhysicsCAS/GainBox.lean) verifies these decisions. A box treats readings as independently variable and can include impossible combinations if an instrument imposes extra correlations.

## Reconstruction check and reproducibility

In a retrospective test we used the [existing convex hull code](../../physics_cas/adaptive.py) to infer the upper line in $(S/P,D/P)$ on Gaussian integer diagonal examples. The independent target formula comes from the diagonal lemma. Restricting the four integer coordinates to $[-1,1]$ gives only three distinct rational points and suggests the false cap $1/4$. Enlarging to $[-2,2]$ gives eight rational points and recovers $1/2-S/(4P)$. The inclusive stress grid $[-7,7]^4$ except zero has 50,624 cases, including 44,672 with irrational $S$. Exact comparisons find 10,704 violations of the first cap and none of the second, with 1,648 equalities for the second. The grids overlap. This [reconstruction](../../reports/gain/controls.json) followed the proof. The proof supplies validity for arbitrary complex entries including nondiagonal matrices.

```sh
scripts/gain --replay
scripts/gain --verify
scripts/kernel PhysicsCAS.GainBound CopyBound.Gain.bound --json build/gain/bound.json
scripts/kernel PhysicsCAS.Gain CopyBound.Gain.overlap --json build/gain/overlap.json
scripts/kernel PhysicsCAS.GainBox CopyBound.Gain.readout --json build/gain/box.json
scripts/kernel PhysicsCAS.GainDiagonal CopyBound.Gain.diagonal_error --json build/gain/diagonal.json
```

The replay compares the 16 reports, generated theorem files, workflow and controls, and checks source hashes in the kernel records. Verify mode invokes Lean on the examples. The separate kernel commands require `leanexport` and `nanoda_bin`. Nanoda accepted the [bound](../../reports/gain/bound.json), [range](../../reports/gain/overlap.json), [box decisions](../../reports/gain/box.json) and [diagonal theorem](../../reports/gain/diagonal.json) in the recorded runs. Each check covers a specific Lean theorem and its dependencies. Interpretation, historical novelty and agreement with an independently specified physical problem require separate work.

## Physical scope

The algebraic motivation is the [Weyl double copy, Luna et al., (3.11)](https://arxiv.org/pdf/1810.08183#page=7). For the observer-dependent decomposition and its quadratic and cubic invariants see [Wylleman, Costa and Natário](https://arxiv.org/pdf/2007.15384#page=15). In this interpretation $Q=E+iH$ packages the electric and magnetic parts of the Weyl tensor. The Euclidean component norm varies with the observer. Its value needs a frame, a scale and a measurement model. The model permits a freely adjusted complex scalar and vector at one event. It does not impose Maxwell propagation, the Einstein equations for a metric, or the dynamics of the scalar. More restrictive hypotheses may be testable with fewer data. We have not established priority for the sharp conditional estimate or the full range theorem.

[Crossing free waves](crossing-waves.md) studies a different question. Requiring Maxwell evolution throughout a region yields a test on a reserved component. Its interval tolerance is absolute and depends on the measured channels.
