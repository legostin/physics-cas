# A local certificate for five tilted winding directions

[Study 108](../108-flux.md) · [Rational centres and matrix witnesses](../../reports/flux/demo.json) · [Integer arithmetic](../../physics_cas/box_jet.py) · [Heat sum](../../physics_cas/flux_theta.py) · [Local test](../../physics_cas/flux_bounds.py)

This note gives the estimates used by the independent centre checker. The claim concerns the full infinite series of [equations (4.15) and (4.16)](https://arxiv.org/pdf/2612.30255#page=33) for the stated reference potential. Corrections to the action, inhomogeneous stability and the three spectator angles are outside the calculation. The computation is a mathematical argument with interval arithmetic. The geometric interpretation and the analytic estimates for the sum have not been formalised in Lean.

## 1. Coordinates and units

Let $P=(X,Y,U,V,F,W,Z)$ be the seven positive periods. The rational normalisations $P_0,D_0$ are given at the top of [flux_bounds.py](../../physics_cas/flux_bounds.py), following [the authors' numerical input](https://github.com/gbdl/ds-frontier/blob/17e778f1a80e3e3f0ec495c77283360f00e2feb4/section5/check_minimum.py). In internal units multiply the inner energy by $K=\prod P_0/(D_0\prod P)$. To obtain $10^{36}V/M_4^4$ multiply the result by $8(2\pi)^8D_0\,10^{36}/\prod P_0$. Thus those reference normalisations cancel. We consider the slice $b=0$ first.

The ten local coordinates $y_0,\ldots,y_9$ are zero at a rational centre of lengths and three shears. The log changes of $Y,U,V,F,W,Z$ are $y_1,\ldots,y_6$. The log change of $X$ is

$$
-y_0/100-y_1+y_2+y_3+2y_4+y_6 .
$$

The changes of $d_x,d_y,d_w$ are $y_7/100,y_8/100,y_9/100$. The log derivative of $K$ has Euclidean norm less than 5. All derivative bounds below use this Euclidean norm. They do not represent physical masses without a kinetic metric.

Use $q=(2\pi)^3$, $\ell=8q/(UVFZ)$, $a=4F/(XY)$, $k=q/(XYFZ)$. For the effective integers $(x,y,G)$ define $A=2qx/(3XVWZ)$, $B=2qy/(3YUWZ)$, $C=Gk$. The non-winding part on the slice is

$$
T=K\left[\frac{2q}{3Z(XU)^2}
 +\frac{(a-\ell)^2+\ell^2(d_x^2+d_y^2+d_w^2)
 +(A-\ell d_wd_x)^2+(B+\ell d_wd_y)^2+(C-\ell d_xd_y)^2}{4}\right].
$$

The positive quantity subtracted from this is

$$
M=K\,64(2\pi)^8\frac{\Gamma(11/2)}{\pi^{11/2}}
\sum_{\nu\in(\mathbb Z+1/2)^5} |v_\nu|^{-11},
\quad
v_\nu=(Uu,Vv,F(t-5s/6)+d_wWs,Ws,Zn)
$$

where $\nu=(u,v,t,s,n)$. The full slice energy is $T-M$.

## 2. Mesh error, including derivatives

Put $L=240$, $\alpha=11/2$, $h=1/10$. Integrate each term in log time $s$ with $t_s=\pi e^s/L^2$. After extracting $K\,64(2\pi)^8/L^{11}$ the integrand is $e^{\alpha s}\exp(-t_s|v_\nu|^2)$. First consider the infinite sum on $s=jh$ with weight $h$.

The scalar trapezoidal estimate is [Trefethen and Weideman, theorem 5.1](https://people.maths.ox.ac.uk/trefethen/publication/PDF/2014_149.pdf#page=16). For $\beta=\alpha,\alpha+1,\alpha+2$, shifting $s$ by an imaginary part of magnitude at most one multiplies the integral of the absolute value of $\exp(\beta s - c e^s)$ by at most $(\cos 1)^{-\beta}<2^8$. Both ends decay uniformly in that strip for $c>0$. The relative mesh error in each positive scalar integral is bounded by

$$
\frac{512}{\exp(2\pi/h)-1}<10^{-23}=\epsilon .
$$

For the metric derivatives, let $Q=t_s|v_\nu|^2$. On $|d_w|\le1/40$, a shear of the vector without $d_w$ changes its length by a factor in $[1-1/40,1+1/40]$. Each of the first three mixed derivatives of the vector on arbitrary unit inputs has norm at most $1.1|v_\nu|$. Indeed, the diagonal log derivatives have magnitude at most one, and in derivative order $j$ the extra term from differentiating the shear contributes at most $j/100$ times the unsheared norm. The ratio $(1+1/40+3/100)/(1-1/40)$ is below $1.1$. The same estimates hold for the reciprocal vector, with the roles of the sheared coordinates exchanged. By differentiating its squared norm,

$$
\|DQ\|\le3Q,\qquad \|D^2Q\|\le7Q,\qquad \|D^3Q\|\le15Q.
$$

These estimates for vector norms imply the mixed bounds directly, without a polarisation factor. In a first or second derivative of the direct integrand, each extra $Q^j$ contributes the integral factor $(\alpha)_j$ with rising factorial convention. Thus $1$, $5+3\alpha$ and

$$
25+2\cdot5\cdot3\alpha+7\alpha+9\alpha(\alpha+1)<600
$$

bound the absolute sums of scalar coefficients in units of the original integral. The derivatives of the direct series are locally dominated by a constant times the convergent power sum. The corresponding integrals and lattice sums of the absolute derivatives are finite. We can therefore use an absolute mesh error of $600\epsilon M$ simultaneously on the value, gradient entries and Hessian entries. For the value alone use $\epsilon M$.

## 3. Two representations at the nodes

For $j\ge0$ use the direct lattice. For $j<0$ apply Gaussian Poisson summation at that node. The common prefactor now includes $h$. On the reciprocal side additionally multiply by $L^5/(UVFWZ)$ and use weight $e^{-3|j|h}$ in place of $e^{\alpha jh}$. The reciprocal sign for integer $(u,v,t,s,n)$ is $(-1)^{u+v+t+s+n}$ and the vector is

$$
v^*=(u/U,v/V,t/F,(s+5t/6)/W-d_w t/F,n/Z).
$$

Its exponent is $Q=\pi L^2 e^{|j|h}|v^*|^2$. This sign and the reciprocal shear follow by inverting and transposing the direct linear transformation before applying the phase of the five half-shifts. The reciprocal zero mode is summed through the last node and then by a geometric series.

Each theta sum factors into the three independent lines $u,v,n$ and the tilted two-plane. The integer numerators of the direct plane are $(6t-5s,6s)$ in twelfths for odd integer labels $t,s$ in this sentence. The reciprocal pair is $(6t,6s+5t)$ in sixths for unrestricted integer labels. One simultaneous reversal is used to halve each plane except for fixed rows. In a block with $Q_b=a r^2+b r k+c k^2$ the program checks $25 b^2\le ac$. This ensures $Q_b\ge0.9(ar^2+ck^2)$. Enumeration includes every block with $Q_b\le256$ by integer square roots. A term is dropped only if its lower exponent exceeds the cutoff or the index bound already excludes it. The first and second derivatives are formed by summing the monomials and their pairwise products with the same Gaussian weights. Keeping a block fixed during differentiation means differentiating a finite subsum at the centre. All omitted derivative terms are bounded separately.

## 4. Absolute truncation error

Let $k$ denote the shifted lattice coordinates before scaling and the final shear, **after** the fixed rational tilt in the corresponding representation. Every direct vector has $|k|^2\ge1$ from four half-integers. Every nonzero reciprocal vector has $|k|^2\ge1$ since either $t\ne0$ or all the remaining coordinates are integers. The five periods lie between 72 and 1560 at the centres, so in both representations

$$
Q\ \ge\ e^{|j|h}|k|^2/16.
$$

At $|j|=84$ this already exceeds 256 for nonzero modes. If we omit a product of blocks, at least one exponent exceeds 256. The full exponent therefore exceeds 256 for every omitted term apart from the reciprocal zero mode, which was summed exactly up to interval error.

The log derivative of the reciprocal prefactor has norm at most $5+\sqrt5<8$. The value and first two derivatives of the prefactor times the Gaussian are bounded, after extracting the prefactor, by $(64+55Q+9Q^2)e^{-Q}$ for $Q>256$. Bound this by $128Q^2e^{-Q}$. The growing mesh weight is at most $(16Q)^6$, and both constant prefactors including $h$ are checked to lie between zero and 1000. Split the exponential into factors with exponents $-3Q/4,-Q/8,-Q/8$. The function $Q^8e^{-3Q/4}$ decreases here.

For each of the two lattices the first $e^{-Q/8}$ sums to at most $32^5$ at each time. Indeed each unit grid, including any shift, contributes at most $1+\sqrt{128\pi}<32$ by unimodality and integration. Sum the shifted coordinate of the tilted plane first. The other $e^{-Q/8}$ is bounded by $e^{-|j|/1280}$ since $e^{|j|h}\ge |j|h$. Summing over each half-line costs at most 1281, again by integration. We obtain the following upper bound in internal units, checked with outward arithmetic in `verify_tail`.

$$
2\cdot1000\cdot128\cdot16^6\cdot256^8 e^{-192}
\cdot32^5\cdot1281<10^{-30}=\tau .
$$

Consequently if the computed finite value lies in $[l,u]$, then $M\le M_+=(u+\tau)/(1-\epsilon)$. We widen every finite jet entry by $600\epsilon M_++\tau$.

All arithmetic above the locator is rational or binary interval arithmetic on a grid of $2^{-224}$. The program encloses $\pi$ by the alternating arctangent series in Machin's identity. For $0\le x\le512$ it evaluates $\exp(-x)$ at $x/4096$ by the alternating tail recurrence from an interval $[0,1]$ at order 30, then squares twelve times with outward rounding. The positive exponential mesh factors use inverses. The bound on $e^{-192}$ uses the cube of a rational upper bound on $e^{-64}$.

## 5. From a centre to a neighbourhood

Use radius $r=10^{-10}$. The same shear bounds hold on the ball since the input shears have magnitude at most $1/50$ and change by at most $r/100$. The positive winding sum has logarithmic speed at most $5+3\alpha<22$. The third differential of $M$ at each point has norm at most $20000M$ there. In fact the bound from the product rule is

$$
5^3 + 3\cdot5^2(3\alpha) + 3\cdot5(7\alpha+9(\alpha)_2)
+15\alpha+63(\alpha)_2+27(\alpha)_3<20000.
$$

This works in arbitrary mixed directions. It uses the direct positive power sum throughout, including at points off centre. Thus $20000 M_+/(1-22r)$ bounds its third differential on the entire ball.

For the tree part expand the squares and bound the sum $A_0$ of absolute coefficients at the centre, leaving every shear monomial outside its coefficient. For example $(A-\ell d_wd_x)^2$ contributes at most $(|A|+|\ell|)^2$ before multiplication by $K/4$. The log slopes of individual amplitudes have norm at most 6 since $X$ has slope norm below 3. The factor $K$ adds less than 5. Every tree term therefore has a log slope of norm at most 17, with at most four linear shear factors of absolute value at most one and derivative at most $1/100$. Leibniz's rule gives the following bound on the third differential of the entire slice energy.

$$
J=\left\lceil\frac{18^3 A_0}{1-18r}+\frac{20000M_+}{1-22r}\right\rceil .
$$

The code checks $C-\ell d_xd_y>0$ throughout the ball using the exponential bounds $1-s\le e^t\le1/(1-s)$ for $|t|\le s<1$. Restoring the wall amplitude $b$ adds an even polynomial with quartic coefficient $64K k^2$ and second derivative at zero

$$
K\left(\frac{64q}{Z(XY)^2}+16k(C-\ell d_xd_y)\right).
$$

The recorded `wall_floor` rounds a uniform lower bound down. All mixed derivatives involving one $b$ derivative vanish at zero. The transverse minimiser is unique at $b=0$ on every vertical line in the cylinder, with no need to sample $b$.

## 6. Curvature and the local minimum

The Hessian $H$ of $T-M$ at the centre must exceed $m_0 I$, with $m_0=1/5$ here. The software checks an interval $LDL^\mathsf{T}$ factorisation after subtracting the shift and a row-sum allowance for the entry errors. Independently it supplies two integer matrices $A,B$ with grid $s=10^{12}$, a diagonal shift $d$ and integer residual $k_0$. The checker requires

$$
|s H_{ij}-A_{ij}|\le1,\qquad
|(A-dI-BB^\mathsf{T})_{ij}|\le k_0,\qquad
d-10(1+k_0)\ge s m_0 .
$$

This proves the bound since $(\sum |x_i|)^2\le10\sum x_i^2$. [GramFloor.lean](../../PhysicsCAS/GramFloor.lean) proves the implication in general dimension. For each [generated example](../../examples/flux/demo.lean) Lean checks the integer residual and the rational inequalities. The entry enclosure of the true Hessian is the interval calculation in Python.

Write $m=m_0-Jr$ and let $g$ bound the Euclidean norm of the gradient at the centre $c$. The program checks $m>0$ and $2g<mr$. The Hessian bound holds throughout the ball by the derivative estimate. Integration along chords gives both a quadratic lower bound from the centre and strong convexity on chords. Compactness gives a unique minimiser $p$ with

$$
\|p-c\|\le g/m<r,\qquad
E(c)-\frac{g^2}{2m}\le E(p)\le E(c).
$$

[Minimum.isolate](../../PhysicsCAS/Minimum.lean) proves this implication for the chord and centre inequalities. The strict interior location gives stationarity, and the transverse polynomial gives the eleventh direction. This certificate does not decide uniqueness outside the ball.

## 7. Independent controls and a failed precision test

The search starts from a floating-point solve. Snapping to a decimal grid and making one rational linear correction supplies a candidate centre only. `--audit` uses the supplied rational centre directly. It recomputes the full jet, the third derivative bound, the matrix witness and the comparison tests.

[The control program](../flux_audit.py) separately integrates in the original length coordinates at 65 decimal digits. It uses Gauss–Legendre nodes on the two halves of the log-time interval, a different split, separate Gaussian sums and complex-step differentiation of the tree. In the first test, 74 nodes per half gave a gradient discrepancy of about $1.15\cdot10^{-20}$ for $G=79854$, just outside the $7.23\cdot10^{-21}$ scale of our absolute allowance. With 112 nodes per half this discrepancy falls below $1.4\cdot10^{-34}$. This change only affects the auxiliary quadrature. The enclosure algorithm and its tolerances are the same for both tests. The auxiliary solver compares all first derivatives and values at eight centres. A separate double-precision Hessian check uses 80 nodes per half and an absolute tolerance of $10^{-9}$.

Only the interval and analytic bounds enter the local certificate. The [numerical controls](../../reports/flux/controls.json) test normalisations, derivatives and sensitivity to the integration scheme. Values labelled `at_center` refer to the supplied rational centre. For the actual extremum use `energy` in the [interval report](../../reports/flux/demo.json).
