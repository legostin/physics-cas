# When can bounded errors manufacture a polynomial law?

[Russian user guide](../../docs/sampling.md) · [Lean statement](../../PhysicsCAS/ProbeAlias.lean) · [Optimal counts and bounds](../../PhysicsCAS/ProbeBudget.lean) · [Run the example](../../examples/sampling/quartic.toml)

At 30% relative error, 15 well-chosen measurements of a pair suffice to exclude every nonzero bivariate polynomial through degree four. At 38%, at least 137 are necessary and 147 suffice. At $\sin(\pi/8)\simeq 38.268343\%$ even observing a whole curve can fail. The same quartic $4XY(X^2-Y^2)$ can be made to vanish on every reported pair, regardless of the underlying curve.

These are worst-case guarantees for exact polynomial equations in two real readings. The positive result requires control over which points to sample. The negative result holds on arbitrary data. This distinction matters when a search engine proposes a law from a finite table.

## Quantifiers and results

Identify $(X,Y)$ with $z=X+iY$. Fix $d\ge1$ and $\rho\ge0$. The possible observations of a true point $z$ form the closed disk $D(z)=\{y:|y-z|\le\rho|z|\}$. A design succeeds if **every** choice of one observation per disk gives full column rank for the matrix of the monomials of total degree at most $d$. In particular the coefficients of the proposed law can be chosen after seeing the observations.

Let $f:T\to\mathbb C$ have arbitrarily large points on each ray from the origin. In [the formal definition](../../PhysicsCAS/ProbeDesign.lean), $T$ is a set of real times. The condition only uses existence. It needs neither continuity nor specified rates of growth. For example, $f(t)=t^{-1}e^{i/t}$ on $(0,1)$ has this property, by choosing $1/t$ in a fixed phase class modulo $2\pi$. Unbounded growth on one line certainly does not suffice.

1. **Sharp radius.** A successful finite selection exists if and only if $\rho<\sin(\pi/(2d))$. See [sharp](../../PhysicsCAS/ProbeAlias.lean).
2. **Exact angular budget.** Below this radius write $\theta=\arcsin\rho$ and define
   $$q=\left\lfloor\frac{2\theta}{\pi-2d\theta}\right\rfloor+1,\qquad M=dq+1.$$
   Among arbitrary designs for homogeneous forms of degree $d$ alone, the minimum is exactly $M$. A regular projective grid attains it. See [exactForm](../../PhysicsCAS/ProbeBudget.lean).
3. **General polynomials.** Write $D_j=j(j+1)/2$. The minimum number $N$ of samples satisfies
   $$\max(D_{d+1},M)\le N\le D_d+M.$$
   The two bounds coincide for $\rho<\sin(\pi/(2(d+1)))$. This is a sufficient range for optimality of the dimension bound. Optimality outside the range is open here. At fixed $d$, as $\theta$ tends to $\pi/(2d)$ from below, $N=\pi/(\pi-2d\theta)+O_d(1)$. This last asymptotic follows by rounding and the displayed inequalities. The [formal results](../../PhysicsCAS/ProbeBudget.lean) give the integer bounds themselves.

For $d=4$ the two budgets differ by at most ten observations even as their common scale diverges. [The numerical certificate](../../examples/sampling/near.lean) proves $137\le N\le147$ and puts a budget of 140 strictly between the endpoints. It leaves that budget undecided.

## Arguments

### The adversary

The lines through the origin with angles $j\pi/d$ are zeros of $H_d(z)=\operatorname{Im}(z^d)$. The coefficient of $X^{d-1}Y$ is $d$. Each point is at angle at most $\pi/(2d)$ from some line. Orthogonal projection to that line displaces the point by at most $|z|\sin(\pi/(2d))$. This includes zero, where the allowed disk is a singleton. Thus a **single** nonzero law works for all inputs once the critical radius is reached. [Projection](../../PhysicsCAS/ProbeCover.lean) and [binomial identity](../../PhysicsCAS/ProbeAlias.lean) are both checked in Lean.

### How many directions?

When $\rho<1$, the angular displacement of a nonzero point is at most $\theta$, by the tangent from the origin to its error disk. Conversely a proposed projective direction within $\theta$ can be realized by orthogonal projection. A nonzero binary homogeneous form of degree $d$ has at most $d$ real projective roots. In [the proof](../../PhysicsCAS/ProbeLines.lean) the vertical direction is handled separately, since division by the first channel would discard that root.

Equivalently, one asks whether $d$ points on a circle of circumference $\pi$ can pierce all the closed angular intervals of length $w=2\theta$ around the input directions. The extremal formula for these intervals is known. For $n$ intervals put $k=\lfloor(n-1)/d\rfloor$. The threshold for guaranteed piercing by $d$ points is $w/\pi\ge k/(dk+1)$. This is the content of [Mazur, Sondjaja, Wright and Yarnall, Theorems 3.1 and 3.2](https://arxiv.org/pdf/2008.01749#page=5), since their $\lceil n/d\rceil-1$ equals $k$. We independently arrived at the formula, then located this prior result. We claim no priority for the circle threshold.

Our [Lean argument](../../PhysicsCAS/ProbeCycle.lean) follows a finite orbit. From an input lift $x$, [jump](../../PhysicsCAS/ProbeGreedy.lean) to the first lifted sample strictly beyond $x+w$. Each jump leaves all intervening samples in a closed interval of width $w$. Failure of a cover implies that every run of $d$ jumps advances strictly less than one lap. Some orbit is periodic with length $L\le n$ and makes $m>0$ full laps. Counting the same $dL$ jumps in two ways gives $dm<L$. Also $Lw<m\pi$. Hence $dm+1\le n$ and $w<m\pi/(dm+1)$. This implies $m\ge q$. The use of periodic points is related to [finite cyclic dynamics](https://arxiv.org/abs/1511.07832), with a different successor rule here.

For the converse, place $M=dq+1$ equally spaced projective directions. Each possible root covers at most $q$ sites because $2\theta<q\pi/M$. There are too few roots. [The formal construction](../../PhysicsCAS/ProbeMesh.lean) forces equality of consecutive perturbed directions along a block of $q+1$ sites using the root count. Its endpoints cannot agree. The [bridge from covers to false laws](../../PhysicsCAS/ProbeArcs.lean) also works with repeated inputs.

### Why the same threshold survives lower powers

This is the step that a count of projective directions alone fails to provide. A general polynomial can curve through points on different rays. Choosing all radii equal, for instance, leaves the quadratic circle equation alive no matter how many directions are used.

Write $P=\sum_{k=0}^d H_k$ in homogeneous blocks. Inductively choose samples ruling out all lower orders. Append $M$ points along the last angular grid. The new radii $R_i$ may differ and must be sufficiently large. Write their possible observations as $R_i(u_i+e_i)$, with $|u_i|=1$ and $|e_i|\le\rho$. Divide each new equation by $R_i^d$ to get

$$
H_d(u_i+e_i)+\sum_{k<d}(1/R_i)^{d-k}H_k(u_i+e_i)=0.
$$

Normalize a proposed nonzero law to have largest coefficient magnitude one. If the conclusion failed for arbitrarily large simultaneous lower bounds on the radii, compactness of the coefficients and error disks would give a normalized limit. The new equations at inverse radius zero kill $H_d$. The old data then kill everything else. This contradicts normalization. [ProbeUniform](../../PhysicsCAS/ProbeUniform.lean) implements this argument with the tube lemma, uniformly over coefficients, errors, and independently varying inverse radii. [ProbeFinite](../../PhysicsCAS/ProbeFinite.lean) converts it back to raw observations.

For each lower order $j<d$ one can use just $j+1$ directions because $2\theta<\pi/d\le\pi/(j+1)$. Including one sample for constants costs $D_d$ points in total before the last row. The universal rank obstruction is [linear dimension](../../PhysicsCAS/ProbeMinimal.lean). The last-row lower bound also applies to mixed polynomials by restricting the coefficient space to homogeneous forms.

## Two related designs with a stronger path hypothesis

[CurvatureProbe.Sweep](../../PhysicsCAS/CurvatureProbe.lean) asks for arbitrarily late exact directions around any shifted centre and unbounded $t^2|f(t)-z|$ at the same hits, as $t\uparrow0$. It implies the radial hypothesis. Two other results are useful on such a path.

- For each rotation, prescribe distinct first-channel levels $x_j$. Select $j+1$ points at level $x_j$ with strictly increasing second-channel values whose products with squared remaining time exceed arbitrary prescribed thresholds. The first $D_{d+1}$ points then suffice for every $d$, on one sequence. The interpolation mechanism is the classical [Berzolari–Radon construction](https://www.math.iit.edu/~fass/Notes590_Ch6.pdf#page=14). The [formal proof](../../PhysicsCAS/PolynomialProbe.lean) eliminates coefficients in descending order using univariate root counts twice.
- For **any prescribed sequence** $E_i\ge0$ of absolute error radii, there is again one increasing sequence of times tending to zero, with the minimum prefixes $D_{d+1}$ working for all $d$ and every independent displacement of size at most $E_i$. In [this construction](../../PhysicsCAS/ProbeSchedule.lean) the row directions have slopes $0,\ldots,j$. Scaling divides the absolute errors by the new radii, so they disappear from the limiting leading block. The times may depend on the whole sequence of budgets. Choosing budgets after the measurements is a different quantifier order.

## Scope and prior work

Robust full rank under admissible point perturbations has a history in computational algebra. See [Abbott, Fassino and Torrente](https://arxiv.org/abs/0706.2316) and [Fassino, Definition 4.2](https://arxiv.org/pdf/0807.3412#page=12). The present work combines a known extremal arc threshold with a normalized leading-block argument on a path, a finite count for mixed degrees, a nested absolute-error design and machine-checked examples. We have not established priority for the combination or its application to curvature. The statement is mathematical. No new interaction or physical law has been observed.

No effective radius, observing clock, model for independent calibration, or usable lower bound on a smallest singular value is supplied. For a fixed successful finite design compactness does imply a positive singular-value minimum on the closed error set. Its practical scale remains to be determined. A small residual is different from an exact zero.

The [replay script](../../scripts/sampling) includes [small exhaustive controls](../sampling_checks.py) that enumerate covering masks independently of the Lean proofs and the Taylor comparisons. They check 163,460 nonempty subset and parameter combinations on regular grids with two through eleven sites. None refuted the lower bound. Tests in 29 eligible lattice cases also attain the exact homogeneous minimum. These finite checks help detect implementation mistakes. The general proof is in Lean.
