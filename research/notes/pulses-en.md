# Matching the full neutral scattering map of vacuum and electromagnetic plane waves

[Study 117 in Russian](../117-pulses.md) · [Main theorem](../../PhysicsCAS/PulseResult.lean) · [Noisy readout](../../PhysicsCAS/PulseStrength.lean) · [Controls](../../reports/pulses/controls.json)

A neutral observer can measure all entrance and exit positions, velocities and affine flight times across a plane wave. Are those data enough to decide whether the Ricci tensor vanished throughout the crossing? **No.** One smooth vacuum wave and one smooth conformally flat electromagnetic wave can agree on all those data, with the same flat coordinate frames on either side. A single local Ricci measurement separates them.

![Two rays in the two waves and the corresponding tidal coefficients](../../reports/pulses/beams.svg)

The upper panels plot unit initial transverse velocities along the two axes, launched at zero displacement. The lower panels show the tidal coefficients. The left column is vacuum, the right column is electromagnetic. Both rays arrive at zero transverse displacement with velocity reversed. The theorem includes arbitrary initial positions and velocities.

## Construction

Use Brinkmann coordinates with $g=-2\,du\,dv+dx^2+dy^2-(p x^2+q y^2)du^2$ and $F=E\,du\wedge dx$. The coefficients depend on $u$ alone. With $\Lambda=0$ and $\mathrm{Ric}_{ab}=2(F_{ac}F_b{}^c-g_{ab}F^2/4)$ the only field constraint is $p+q=2E^2$. The transverse Weyl coefficients are $\pm(p-q)/2$.

Let $h$ be smooth, vanish outside $(0,1)$ and equal one on $[1/4,3/4]$. For any $r\ge-1$ there is a $z\in(0,48]$ with the following property. Use four unit cells indexed by $j=0,1,2,3$. Set $E=\sqrt{z(1+r)/2}\,h(u-j)$. In even cells set $(p,q)=zh(u-j)^2(1,r)$ and swap them in odd cells. All three functions are zero outside $[0,4]$ and smooth across the joins.

On crossing geodesics $L=du/d\lambda$ is constant and nonzero. Use $u$ as affine parameter and set $m=-g(\dot\gamma,\dot\gamma)/L^2$ with dots denoting $d/d\lambda$. Primes below denote $d/du$. Then $x''+px=y''+qy=0$ and $2v'=m+(xx'+yy')'$. The common endpoint map is

$$
(x,x',y,y')_4=-(x,x',y,y')_0,\qquad
v_4=v_0+2m,\qquad v'_4=v'_0,\qquad\Delta\lambda=4/L .
$$

At $r=-1$ the solution is vacuum with nonzero Weyl tensor somewhere. At $r=1$ the Weyl tensor vanishes and the Ricci tensor is nonzero somewhere. This difference is invariant under isometries. The exit is a conjugate point of multiplicity two for rays from a common entrance point. The metric stays smooth.

## Why the tuning exists

One pair of cells acts by $BA$ and $AB$ on the two axes. The matrices have determinant one by the Wronskian and equal traces by cyclicity. Trace zero implies that their squares are both $-I$. We supplied the alternating layout and the sign goal. The [exact search](../../examples/pulses/demo.lean) gives this trace and the first successful repetition count among strict elliptic traces.

More generally, [`Pulse.shoot`](../../PhysicsCAS/PulseTransfer.lean) tunes $X''+zP(u)X=0$ to **every** transfer trace in $[-2,2)$ on $[0,T]$. Assume only that $P$ is continuous and $P\ge k>0$ on $[a,b]\subset(0,T]$. Then some $0<z\le12/((b-a)^2 k)$ works, regardless of the sign off that window. Here the first half-unit plateau gives 48.

For a proof take $Y(0)=0$, $Y'(0)=1$. At the upper scale $Y$ cannot stay positive over the whole window. Set $\chi=(u-a)(b-u)$ and $\Phi=((b-a)^2+\chi)\chi$. Then $\Phi''=-12\chi$ and $Y'\Phi-Y\Phi'$ would be nonincreasing with a negative initial and a positive final value. The quotient $Y(u)/u$ extends continuously to one at the origin. At the first scale where its minimum on $[0,T]$ reaches zero, the contact has to be at $T$, since a double zero would violate the unit Wronskian. Thus $Y(T)=0$, $Y'(T)<0$. The transfer is triangular with negative reciprocal diagonal entries, hence trace at most $-2$. The trace starts at 2. Continuous dependence, proved by [weighted contraction](../../PhysicsCAS/LinearFlow.lean), suffices.

## An internal measurement

At $u=1/2$, calibrated transverse tides give $q/p=r$ even if the scale is unknown. For the [explicit smooth plateau](../../PhysicsCAS/PulseCells.lean) in $[0,1]$ and $-1\le r\le1$, $p\le z$. Comparison against $\sin(\pi u/4)$ up to the first focus gives $z>c=\pi^2/16$. Strictness uses $p(0)=0$. The two extreme Ricci readings are zero and $2z>2c$. An absolute error at most $c$, including equality, is tolerable with a threshold at $c$. For any two distinct ratios $r,s$ in the range, errors at most $c|r-s|/4$ in each tidal component suffice. These are sufficient bounds in the specified affine units.

## Checks and scope

Run `scripts/pulses --replay` from the project root. Use `scripts/pulses --verify` to regenerate the reports and check ten certificates in Lean. The [general solver](../../docs/pulses.md) finds all common strict elliptic traces for constraints $M^{n_i}=\pm I$. It certifies the polynomial reduction in both directions, root existence and completeness, and the existence of a pair of physical transverse transfers for each root. The four-dimensional scattering theorem concerns the four-cell example.

[SymPy](../pulses_audit.py) independently checks all Riemann and Weyl components. [RK4](../pulses_numerics.py) gives approximate scales 2.789550543 and 0.873698587 for the two extreme cases. The tests use both fundamental columns on both axes, an additional launch and a direct longitudinal integral. Neither uniqueness nor optimal bounds on $z$ are claimed.

Relevant antecedents include [alternating-gradient focusing](https://www.cern.ch/ab-abp-rlc/AP-literature/Courant-Snyder-1958.pdf#page=6), [combined plane waves](https://arxiv.org/abs/gr-qc/0009016), [caustics](https://arxiv.org/abs/1202.0540), and [the finite memory data of plane waves](https://arxiv.org/abs/2407.00174). The [OpenAI focusing theorem](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/ComparatorChallenges/VacuumWaveFocusing.lean#L704-L735) concerns vacuum approximation of Einstein–Vlasov backgrounds with optical tests along the slab. This study concerns exact equality at two cuts in a different geometry. Priority for the specific construction is undetermined. It tests the information content of neutral trajectories. The waves are transversely infinite. Charged probes, co-propagating rays and isolated asymptotically flat collapse are outside the theorem.
