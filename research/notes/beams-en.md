# Exact neutral scattering degeneracy in arbitrarily weak plane waves

[Study 118](../118-beams.md) · [Lean entry point](../../PhysicsCAS/Beams.lean) · [Example certificate](../../examples/beams/demo.lean) · [Numerical checks](../../reports/beams/controls.json)

## Statement

Use a fixed Brinkmann frame and the Einstein–Maxwell normalization in which

$$
g=-2\,du\,dv+dX^2+dY^2-(pX^2+qY^2)\,du^2,\qquad F=E\,du\wedge dX,\qquad p+q=2E^2.
$$

For every $D>0$ and $0\le a<c\le4$, there are two smooth nonflat plane waves with profiles vanishing outside $(a,c)$.

* One is vacuum with $p=-K$, $q=K$, $F=0$.
* The other is conformally flat with $p=q=E^2$ and $E\not\equiv0$.

Everywhere $|K|,|E|,E^2<D$ in these units. No nontrivial scalar Jacobi solution has two distinct zeros on $[0,4]$ in either transverse channel. For all neutral geodesics with $u$ as affine parameter, identical data at $0$ yield identical positions and velocities at every cut outside $(a,c)$ in the slab. This includes the longitudinal data. See [weak fields](../../PhysicsCAS/BeamWeak.lean), [compression](../../PhysicsCAS/BeamZoom.lean) and [the localized theorem](../../PhysicsCAS/BeamWindow.lean).

An immediate consequence is an exact observability threshold. For fixed axes, launch one neutral light ray with $X=Y=1$ and $\dot X=\dot Y=0$. The isotropic wave preserves $X-Y=0$. Every nonflat smooth vacuum alternative of this polarized form is detectable from this one scalar on a prescribed set of times if and only if that set is dense in the slab. Indeed, equality of $X$ and $Y$ everywhere gives $\ddot X=KX=-KY=0$, hence $X=1$ and $K=0$. Any missing open interval admits the pair above. [One-ray test](../../PhysicsCAS/BeamDiagonal.lean) and [two-launch identification of general scalar profiles](../../PhysicsCAS/BeamRecovery.lean) assume exact measurements.

## Construction

Write $h(t)=S(4t)S(4-4t)$ for the standard smooth step $S(t)=\eta(t)/(\eta(t)+\eta(1-t))$, where $\eta(t)=\exp(-1/t)$ for positive $t$ and vanishes elsewhere. Let $H$ be the integral of $h$ from zero to one and let $J''=h$, $J(0)=J'(0)=0$. Define

$$
T(t)=(t-1/2)h(t),\qquad G(t)=J(4t-1)-J(4t-2),
$$

$$
f(s)=T(ns)-T(n(1-s)),\qquad g(s)=G(ns)+G(n(1-s))-H.
$$

For $0<\varepsilon\le1$ and $n>34+2\varepsilon^2$ put $w=\varepsilon f$, $C=1-\mu\varepsilon^2g$. By [reflection, monotonicity and explicit integral bounds](../../PhysicsCAS/BeamTune.lean), there is a unique $\mu\in(0,2/(n-2)]$ making

$$
m=\int_0^1e^{2w}ds=\int_0^1 e^{-2w}ds=\int_0^1 C^{-2}ds.
$$

The estimate on $n$ is sufficient. At points with $g''\ne0$ one has $f'=n$. Thus

$$
A=w'\sqrt{1+\mu g''/(n^2 C)},\qquad A^2=w'^2-C''/C.
$$

The radicand is strictly positive. This gives a smooth signed field even across zeros of $w'$. Solve $b''=w'^2b$, $b(0)=1$, $b'(0)=0$, and set

$$
\alpha=4/\int_0^1 b^{-2}ds,\qquad du/ds=\alpha/b^2,\qquad
K=b^4w''/\alpha^2,\qquad E=b^2 A/\alpha
$$

with $u(0)=0$. For any transverse solution $x$ in the three channels $-K,K,E^2$ take $r=e^w,e^{-w},C$, respectively. Then

$$
b(s)x(u(s))/r(s)=x(0)+\alpha\dot x(0)\int_0^s r^{-2}dt.
$$

The integral is strictly increasing, so a nonzero solution cannot vanish twice. All three positive functions $r$ have value one and derivative zero at both ends. With $B=b(1)$ and $V=b'(1)$ the three transfer matrices coincide,

$$
M=\begin{pmatrix}1/B&\alpha m/B\\-V/\alpha&B-Vm\end{pmatrix},\qquad \det M=1,\quad V>0.
$$

The neutral longitudinal shift follows by integrating $(x\dot x)^{\cdot}=\dot x^2-px^2$ in each channel. At fixed $n=37$ the profiles become arbitrarily small as $\varepsilon$ decreases. To fit a prescribed gap, compress time by $\lambda=(c-a)/4$ while scaling $K$ by $\lambda^{-2}$ and $E$ by $\lambda^{-1}$. Start below $\lambda^2\min(D,1/64)$. A [separate positivity argument](../../PhysicsCAS/BeamSeparation.lean) rules out conjugate cuts on the full slab including both added flat stretches.

## Meaning

[Plane-wave memory](https://arxiv.org/abs/2407.00174) and [conjugate points](https://arxiv.org/abs/1202.0540) have an extensive literature. The particular result to compare with prior work is the combination of pure source classes, exact equality for all crossing neutral probes, arbitrarily small fields, no conjugate cuts in the slab and arbitrary localization. Priority is unestablished. Plane waves are infinite transversely. The argument concerns exact fixed-time measurements and fixed polarization axes. It leaves charged probes, stability under noise and general spacetimes open.

Run `scripts/beams --replay` to reproduce the examples and `scripts/beams --verify` to check the Lean certificates. [Sensor placement](../../PhysicsCAS/BeamSchedule.lean) uses a covering chain and a matching lower bound from disjoint gaps. [Numerical integration](../beams_numerics.py) provides an independent diagnostic of the transfer formula, including parameter values beyond the sufficient bound.
