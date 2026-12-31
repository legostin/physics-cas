# Enclosing inverse branches with two controlled observables

[Study 110](../110-matching.md) · [Search](../../physics_cas/matching_search.py) · [Generic enclosure](../../physics_cas/isolate_system.py) · [Model bounds](../../physics_cas/matching_bounds.py) · [Local inverse theorem](../../PhysicsCAS/LocalInverse.lean)

## 1. Twelve coordinates and two targets

Use the model, units and ten field coordinates of the [verification of study 108](flux-verification.md). In this note $f$ denotes the full dimensionless reference energy on the $b=0$ slice in the internal units of that calculation. Set $E=\mathcal U f$ with $\mathcal U=10^{36}8(2\pi)^8 D_0/\prod P_0$. The variable $E$ is the vacuum energy in units of $10^{-36}M_4^4$.

For a candidate centre $(x_0,1,G_0)$ with $x_0\ne 0$, $G_0>0$, introduce two log changes $h,k$ by $x=x_0 e^h$ and $G=G_0e^k$. Let $u=(y,h,k)$ contain the ten field coordinates and these two controls. They enter the first and third mixed amplitudes multiplicatively. The tilt and winding geometry are unchanged. With $P=XYUVFW$, write $\beta=(-0.01,0,2,2,3,1,1,0,0,0,0,0)$. Then $P(u)=P(0)\exp(\beta\cdot u)$. The matching equations are

$$
F(u)=\left(\nabla_y f(u),\ f(u)-\frac{E_*}{\mathcal U},
\ \exp(\beta\cdot u)-\frac{P_*}{P(0)}\right)=0 .
$$

Here $P_*=P_{\rm ref}/r_*$ and $r_*=g_4^2/g_{4,0}^2$. The reference wall product is an interval from the isolated minimum of [study 109](../109-dilation.md). We refine its rational centre once and repeat its minimum certificate. The [control](../../research/matching_audit.py) bounds the distance to the old centre in the old log chart using $|\log(1+z)|\le |z|/(1-|z|)$, then adds the new position bound. The entire refined location lies inside the original uniqueness ball. This identifies the reference independently of which iteration the root finder used.

The control directions are external parameters. Only the ten field coordinates, with the separate amplitude $b$, enter the minimum test. No stability of motion in flux space is assumed. The three spectator angles of the leading potential remain flat.

## 2. Derivative bounds

Entries of $F(0)$ and $DF(0)$ are enclosed by rational intervals. For the upper ten rows use the corresponding rows of the full $12\times12$ energy Hessian. The next row is the full gradient. The last row is $\beta$. All dependence on the targets is in the constant terms. This allows one verification to cover an entire rectangle of targets.

The [interval jets](../../physics_cas/flux_bounds.py) use the same winding error and derivative estimates as study 108. We check why the same third derivative bound works with two additional variables. The only changed log slopes of amplitudes are

$$
-\ell_X-\ell_V-\ell_W-\ell_Z+h,\qquad
-\ell_X-\ell_Y-\ell_F-\ell_Z+k,
$$

where $\ell$ denotes the linear log change from the centre. Their Euclidean norms are below 6 since $\ell_X=-0.01 y_0-y_1+y_2+y_3+2y_4+y_6$. Products of two amplitudes and the common factor have log slope below 17. The bound with 18 including shear derivatives therefore still applies. The winding contribution is independent of $h,k$. The same lower estimate on the $b$ curvature holds because the log slope of the positive amplitude $Gq/(XYFZ)$ is below 6 throughout the ball.

On the domain of radius $D=10^{-10}$ take $T$ to bound the norm of the third differential of $f$, and let $H$ bound the full centre Hessian norm using an interval Frobenius estimate. On the radius $R\le D$ ball one can use

$$
\|DF(u)-DF(0)\|\le L R,\qquad
L=T+H+\lceil TD\rceil+26 .
$$

The three blocks contribute at most $TR$, $(H+TD)R$ and $\|\beta\|^2 e^{\|\beta\|D} R$ in operator norm. The last coefficient is below 26. The Euclidean norm of their concatenation is bounded by the sum of the three norms. The lower Hessian bound on the field block is $1/5-TR$. A separate interval factorisation and an integer Gram witness establish the centre bound. The transverse $b$ curvature is positive, and all mixed field derivatives containing one $b$ derivative vanish at $b=0$. Each zero in the ball therefore gives a strict local minimum at its own fixed controls.

## 3. Isolate the inverse

Round the central interval Jacobian midpoints to multiples of $10^{-25}$, obtaining $J$. Check that it is invertible and compute $A=J^{-1}$ in exact rational arithmetic. Bound

$$
\|A\|\le B,\qquad \|F(0)\|\le\epsilon,\qquad\|DF(0)-J\|\le\delta
$$

by outward Euclidean or Frobenius norms. The first norm bound uses the inverse of the rounded matrix. The error bound compares the rounded matrix with both ends of every enclosure. No assumption is made about numerical errors in the original locator.

For $\kappa\ge B(\delta+LR)$, the map $\Phi(u)=u-AF(u)$ has Lipschitz constant at most $\kappa$ on the closed ball by the mean value inequality. When $\kappa<1$ and $B\epsilon+\kappa R<R$, this is a self-map with a unique fixed point in the ball, strictly in its interior. Because $A$ is invertible the fixed point solves the matching equations. The same estimate makes $DF$ injective throughout the ball and hence bijective in equal finite dimensions. This is the argument of [LocalInverse.isolate](../../PhysicsCAS/LocalInverse.lean) and [Matching.uniform](../../PhysicsCAS/Matching.lean). Applying the implicit function theorem to these interior points gives a locally smooth response. Local uniqueness makes these responses agree on overlapping target neighbourhoods within a given ball.

## 4. Enclose the response

Let $H_*=DF(u_*)$ for one such solution and let $v=H_*^{-1} e_j$ for a coordinate vector. Put $\eta=\delta+LR$. From $v=A e_j-A(H_*-J)v$,

$$
\|v\|\le \frac{\|A e_j\|}{1-\kappa},\qquad
|v_i-A_{ij}|\le
\frac{\|e_i^\top A\|\,\|A e_j\|\,\eta}{1-\kappa}.
$$

[LocalInverse.response](../../PhysicsCAS/LocalInverse.lean) proves the latter inequality for a general bounded output functional. In Python the nominal row and column norms and the entry bounds are rounded outwards. The row-specific estimate matters because some of the log-length responses are much smaller than the largest entry of $A$.

With zero-based numbering, column 10 multiplied by $1/\mathcal U$ gives $du/dE_*$ at fixed gauge coupling. Column 11 multiplied by $-P_*/P(0)$ gives $du/d\log g_4^2$ at fixed energy. Rows 6, 10 and 11 give log changes for $Z,|x|,G$. Since $(M_4\ell_{11})^2=P_*Z/[8(2\pi)^8]$, the log response of this gravitational scale is the $Z$ response in the energy column and the $Z$ response minus one in the coupling column.

The [finite-step test](../../reports/matching/controls.json) re-solves the field equations at nearby targets. It checks the local estimates numerically without using the inverse of the augmented system. The steps exceed the small certified target rectangles, so the test does not certify the intervening paths.

## 5. Verification boundary

The Lean library establishes the functional implications of derivative, separation and curvature bounds. The generated Lean files check the scalar certificate inequalities, integer matrix lower bounds, arithmetic of intervals and flux conditions. The analytic bounds of the winding calculation, translation of the action into the energy jet, exact construction of $J^{-1}$, its norm and interval propagation in the [Python checker](../../physics_cas/matching.py) remain outside the Lean kernel. No count of solutions outside the isolated balls is certified.
