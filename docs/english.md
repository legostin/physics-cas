# Physics CAS

[Русская документация](../README.md) · [Models and proofs](../examples/) · [Research reports](../reports/)

Physics CAS explores conserved quantities, symmetries and model constraints. The original mechanics mode handles the line and the plane. Supply a force law and a degree bound. SymPy solves for polynomial first integrals, and an optional Lean 4 step checks conservation along trajectories. Physical dimensions use [Physlib](https://github.com/leanprover-community/physlib).

## Testing a field relation beyond one event

[Crossing waves](../research/notes/crossing-waves.md) classifies a shared-scalar product of two Maxwell fields for plane-symmetric free spin two with two varying profiles. It proves that the factors inherit the symmetry. The [measurement workflow](../examples/workflow/crossing.toml) reserves a channel for testing and computes an absolute interval tolerance. The examples are synthetic.

[Plane products](../research/notes/plane-products.md) studies the general degree problem with plane symmetry imposed on both factors. The `prolong` command derives equations by differentiation and finds polynomial certificates of relations between observables. Try the [diagram](../examples/prolong/modes.html) or run

```sh
uv run --locked python -m physics_cas prolong examples/prolong/first.toml --json build/jets.json --verify
uv run --locked python -m physics_cas prolong --resume build/jets.json --read examples/prolong/mixed.toml --verify
scripts/prolong --replay
scripts/crossing --replay
```

[Axial waves](../research/notes/axial-waves.md) removes the plane assumption on **both** Maxwell fields when $Q_{xz}=Q_{yz}=0$. With two moving profiles and a separate free scalar for each square the exact minimum is two for $Q_{zz}=0$ and three otherwise. The [trace command](trace.md) projects the hidden amplitudes and tests every resulting branch against a supplied conservation law. The [generated proof](../PhysicsCAS/TraceWave.lean) starts from the six input equations. Its [application](../PhysicsCAS/TraceAxial.lean) recovers the obstruction from the normalized Maxwell and scalar equations.

~~~sh
uv run --locked python -m physics_cas trace examples/trace/wave.toml --verify
scripts/trace --replay
~~~

[Independent scalars](../research/notes/independent-scalars.md) treats two Maxwell squares with separately chosen denominators. In the plane model, allowing an arbitrary finite sum of separated products in each denominator still forces a vanishing longitudinal column. Exempting one denominator permits a nonzero longitudinal diagonal. The `separate` command infers constant weights and parameter constraints from rational maps of two varying profiles.

~~~sh
uv run --locked python -m physics_cas separate examples/separate/ratio.toml --verify
uv run --locked python -m physics_cas separate examples/separate/discover.toml --verify
scripts/separate --replay
~~~

## Generating geometric hypotheses

~~~sh
uv run --locked python -m physics_cas origin examples/origin/toy.toml
uv run --locked python -m physics_cas origin examples/origin/linked.toml
scripts/origin --replay
~~~

[Origin](origin.md) generates profiles of compact radii and gauge kinetic terms. One light mode sets the responses of all sources, materials and energy gaps. [Study 069](../research/069-origin.md) tests 2,339 profiles. All 1,214 profiles with nonzero volume and three nonzero gauge exponents fail the MICROSCOPE alloy test at full coupling under the assumed matching. A [conditional Lean bound](../PhysicsCAS/Origin.lean) covers a continuous range of input coefficients. Allowing a small common projection restores compatibility, including zero. The profile selection experiment uses synthetic clock data. The gauge groups are inputs.

[Mirror](mirror.md) imposes a reflection symmetry, derives quadratic responses and ranks material pairs by their guaranteed free-fall signal conditional on an oscillation of the fine-structure constant. [Study 070](../research/070-mirror.md) proves a beryllium–rhodium bound on up to three pairs of radii, gives a four-pair counterexample and constructs a two-source test that also covers six pairs. These predictions depend on a specific matching law and a coherent, weakly perturbing scalar background.

[Tone](tone.md) bounds a sinusoid at a specified period with arbitrary phase, uncertain exposure windows and optional linear drift. [Study 071](../research/071-tone.md) uses 94 optical frequency ratio measurements from [PTB](https://doi.org/10.7795/720.20210126). At a signal period of 400 days and triple total uncertainties a [Lean theorem](../examples/tone/robust.lean) bounds the relative variation in the fine-structure constant by 10.557 × 10⁻¹⁸ even if one measurement is lost, conditional on the compiled contrasts, their dependencies and a single response. Zero is allowed. Model exclusions depend strongly on the assumed field amplitude. `scripts/tone --replay` uses the derived constraints. `scripts/tone --source build/tone/ptb.zip` verifies them against the original archive.

[Sweep](sweep.md) tests continuous frequency intervals and freezes a fitted law before evaluating the next readings. In [study 072](../research/072-sweep.md), the selected sinusoid plus drift had a larger maximum standardized error than the linear trend alone on the later observations of all seven overlapping splits. The search recovered an injected 200-day period. The [uniform lower bound](../examples/sweep/long.lean) over periods from 250 to 1,600 days assumes the compiled contrasts. Removing one specific measurement already makes a linear trend fit within twice the reported uncertainties.

[Budget](budget.md) bounds the curvature of a quadratic signal in terms of total field energy. For a diagonal response the bound holds at any frequencies. For general mixing the optimal enhancement factor is $(r+1/r)/2$ where $r$ is the ratio of the largest and smallest positive frequencies. [Study 073](../research/073-budget.md) tests the bound on 94 PTB clock comparisons. The nonzero lower bound at twice the reported uncertainties vanishes on losing one particular reading. At 1.8 times those uncertainties a [Lean certificate](../examples/budget/spare.lean) still rules out a specified energy cap after any two losses, given the aggregated measurements. This does not establish a field detection.

[Reciprocity](reciprocity.md) cancels unknown symmetric responses between an optical clock signal and composition-dependent gravity. [Study 074](../research/074-reciprocity.md) generates four families with a mixed quadratic coupling. In the two-channel model four Earth and Sun comparisons attain the same worst-case bound as all 56. Allowing an independent electron-mass response removes this bound. A third source restores a test for the example library. [Predictions](../reports/reciprocity/later.json) and the [injected failure](../reports/reciprocity/changed.json) use synthetic measurements.

[Anchor](anchor.md) transfers a bound between experiments without assuming simultaneous observations. [Study 075](../research/075-anchor.md) uses 94 PTB comparisons and 19 MICROSCOPE segments. For a specific discrete geometry the radial force stays positive for up to 140 zero-background coordinates and can change sign at 141. Two example signals meet both sets of stipulated tolerances yet give [opposite prospective contrasts](../reports/anchor/transfer.svg). The energy threshold is conditional on attributing the residuals to a field, a specific clock response and a bound on the satellite filter weights. Allowing three times the reported clock uncertainties removes it. [Transfer rules](../research/075-transfer-plan.md) separate extrapolation of a fixed trend from testing the oscillation alone.

[Holdout](holdout.md) tests frozen predictions on later data. [Study 076](../research/076-holdout.md) rules out both full extrapolations on the PTB Sr4 series. A common flat background still admits both oscillating shapes and a constant at every time inside the measurement windows. The raw data audit uses the two Zenodo archives and the original PTB data.

[Hierarchy](hierarchy.md) combines amplitude and curvature constraints without scanning phases or periods. [Study 077](../research/077-hierarchy.md) tests four response profiles against 98 PTB comparisons. With a common calibration, twice the published uncertainties and the assumed 1% energy cap, even the strongest purely mixed profile needs a period of at least 6,220 days. [Allowing separate offsets](../reports/hierarchy/frontier.svg) relaxes that bound to 3,666 days. One missing observation can remove the exclusion.

[Alignment](alignment.md) discovers polynomial identities among readouts, predicts a missing complex amplitude and constructs compatible real quadratic responses. [Study 078](../research/078-alignment.md) finds a cubic constraint linking two second harmonics and a sum line in clock and free-fall signals. It handles a 3:1 frequency collision separately. [Joint source bounds](../reports/alignment/sources.svg) test spectator cancellations for Earth and Sun. All spectra are synthetic.

[Mixing](mixing.md) checks continuous mass and phase ranges for two free modes with arbitrary mixing. [Study 079](../research/079-mixing.md) rules out both periods at or below 6,250 days under a specified energy cap, common calibration and deterministic gates. Two refitted trajectories pass 102 E3/Sr windows. An unconstrained Fourier fit also passes. A [frozen protocol](../research/079-transfer-plan.md) transfers the two trajectories to E3/E2 and E3/Cs.

[Relay](relay.md) transfers fixed waveforms to other instruments. In [study 080](../research/080-relay.md), both frozen predictions and the null pass two additional PTB series. On E3/E2 any nonzero nonnegative mixture needs a wider tolerance than the constant control with a common level. [Response curves](../reports/relay/ranges.svg), sign changes and deletion checks are exploratory.

[Predict](predict.md) checks implications across an entire two-mode family. In [study 081](../research/081-predict.md) every source-compatible pair with periods up to 7910 days has the wrong ordering on the active E3/E2 measurements. For full windows and fixed response, matching the constant control is excluded through 9700 days. A refit works at 9725.607 days. [Bounds and examples](../reports/predict/curve.svg) are exploratory.

[Shield](shield.md) synthesizes periodic interactions with specified local Hessians. [Study 082](../research/082-shield.md) finds [three minimal eight-sector translation groups](../reports/shield/copies.svg) cancelling arbitrary common matter terms through cubic order. If the leading residual alone supplies the mass matrix, one group fails the clock curvature test at a 1% local energy share. This conditional test does not establish radiative stability.

[Vacuum](vacuum.md) tests a common exponential mass source. [Study 083](../research/083-vacuum.md) rules out [all 35 minimal groups](../reports/vacuum/stability.svg) within a stated parameter range. For two skew eight-sector groups the origin is a saddle at every positive scale in this model. Ten-sector alternatives predict a frequency hierarchy and pass one necessary curvature test. The assumed potential is not derived from QCD.

[Evolve](evolve.md) bounds nonlinear trajectories and propagates them to other clocks and free fall. In [study 084](../research/084-evolve.md) a ten-sector potential passes all 102 E3/Sr windows under the stated assumptions. A constant requires less tolerance in both additional clock series. A [three-date test](../reports/evolve/prediction.svg) distinguishes fixed trajectories. Its predictions are sensitive to the initial state.

[Segment](segment.md) covers a continuum of initial states, finds sparse measurements and verifies both a sufficient accuracy and an indistinguishable pair at larger errors. In [study 085](../research/085-segment.md), varying one velocity makes the original triple ambiguous. [Four other dates](../reports/segment/design.svg) separate the two specified families provided the instruments reach the required precision.

[Virial](virial.md) extracts a signed prediction for a second instrument without fitting phases. [Study 086](../research/086-virial.md) proves a curvature bound from energy, allows independent affine backgrounds and checks different exposure profiles with a common centroid. [Two triples](../reports/virial/source.json) force a sign with matched exposures. They share two clock measurements. No synchronized differential acceleration data are claimed.

[Saddle](saddle.md) searches for alternative initial states in a fixed periodic potential. [Study 087](../research/087-saddle.md) finds [opposite signs](../reports/saddle/ambiguity.svg) of a differential acceleration contrast with paired clock predictions differing by less than 8.47 × 10⁻²² over 13,000 days. The low potential path connects configurations. No dynamical transition or simultaneous detection is claimed.

[Assay](assay.md) designs pairs of mixtures and derives upper bounds on their discrimination power. [Study 088](../research/088-assay.md) finds [71 of 351 triples](../reports/assay/materials.svg) that can determine the sign of a shared coupling in an affine matter model with four uncertain nuclear coefficients. Element-specific offsets of about 4.37 × 10⁻⁶ can hide the difference for every mixture of the six elements. Measurement examples are synthetic.

[Torus](torus.md) searches for a common geometric origin of periodic mass and gauge responses. [Study 089](../research/089-torus.md) constructs constant-volume profiles with [ten active and five additional radii](../reports/torus/radii.svg) and derives an integer-exponent criterion. This is a kinematic construction. An allowed cubic term can spoil the vacuum hierarchy and a finite ordinary potential cannot enforce the curved surface at all velocities.

[Casimir](casimir.md) computes interval bounds on the one-loop Hessian for a full tower of periodic massless modes. [Study 090](../research/090-casimir.md) excludes [every stationary offset](../reports/casimir/phases.svg) of the five additional radii at equal scales for one uncompensated scalar under the earlier clock assumptions. The resulting mass bounds apply only to this model and spectrum.

[Radiative](radiative.md) searches a library of two orthogonal waves for isometric completions with one-loop masses. [Study 091](../research/091-radiative.md) classifies [all stationary offsets](../reports/radiative/selection.svg) within four specified searches. Eighteen circles suffice for a local minimum passing a necessary small-oscillation clock test. Full trajectories and transverse stabilization require additional tests.

[Exposure](exposure.md) uses finite clock windows and an energy cap to test nonlinear motion without fitting initial conditions. [Study 092](../research/092-exposure.md) combines 128 bounds on motion with 384 bounds on stabilizing other stationary phases. The [upper limits on the gravitational action coefficient](../reports/exposure/bounds.svg) are conditional on the chosen torus, spectrum, matter potential and energy budget.

[Pendulum](pendulum.md) brackets a field scale and bounds the nonlinear trajectory. [Study 093](../research/093-pendulum.md) tests five torus geometries at an assumed electron mass scale. Four full-series fits pass 102 windows, but all five early fits [miss every later window](../reports/pendulum/plot.svg). The split is retrospective. A constant needs a smaller tolerance on both additional clock series.

[Drift](drift.md) bounds the affine background over continuous frequency bands. [Study 094](../research/094-drift.md) treats all allowed initial states of five torus geometries. For a common calibration and an every-instant tolerance, a fit needs a [positive trend](../reports/drift/trend.svg) strictly between 10 and 30 in units of 10⁻²¹ per day. Geometry S fails even for arbitrary positive averages. The model does not explain the trend.

[Phase](phase.md) bounds a common slope with arbitrary nonnegative exposure in each observation window. [Study 095](../research/095-phase.md) tests the five geometries from 093. Even with unknown timing they need a [positive drift](../reports/phase/windows.svg). The necessary interval is (1.4, 50) for a shared calibration or (1, 60) for an offset spread up to 10⁻¹⁸, in units of 10⁻²¹ per day.

[Poles](poles.md) tests integrated spin-two exchange between pairs of vector modes. [Study 096](../research/096-poles.md) gives [two-sided bounds](../reports/poles/bands.svg) on a selected narrow-pole contribution. The first certified excesses occur at bin edges of 96 and 76 MeV for 19 and 20 extra dimensions. These estimates assume the spectrum persists to those energies. They provide no experimental cutoff.

[Sumrule](sumrule.md) links electron form factors to the spectrum of charged excitations. [Study 097](../research/097-sumrule.md) requires at least 35 additional Dirac species below 1 MeV if the selected direct exchange stays within 1% of photon exchange. It also bounds [two positive contributions](../reports/sumrule/charge.svg) to the magnetic anomaly. The result assumes local dynamics on nine shared circles. Other contributions can cancel the magnetic shift.

[Opacity](opacity.md) compares massive vector exchange with absorptive photon vacuum polarization. [Study 098](../research/098-opacity.md) covers continuous ranges of radii from 512 classes. At 80% of the reduced gravity scale, at least one of the [two normalized responses](../reports/opacity/scales.svg) exceeds unity under shared local kinetics, a Dirac tower and a gravity scale of at least three electron masses. This tests the size of individual terms in a model.

[Tension](tension.md) removes unknown volume terms from vacuum energies on wrapped subtori. [Study 099](../research/099-tension.md) bounds the [residual harmonics](../reports/tension/residue.svg) of two periodic massless towers. Arbitrary real weights of either sign require eighth order in the squared scale for a uniform bound. Observability and the full vacuum structure remain open.

[Polygon](polygon.md) detects independent rotations and tests mixing of the two field directions. [Study 100](../research/100-polygon.md) classifies the [1,023 nonempty subsets](../reports/polygon/protection.svg) and proves a prime-order criterion. For the correlated exponential, [Lean proves a lower bound](../PhysicsCAS/Polygon.lean) on the absolute mixed derivative at all positive scales in the specified coupling range. The complete vacuum and kinetic sector remain open.

[Hessian](hessian.md) computes the space of mass matrices generated by symmetric corrections. [Study 101](../research/101-hessian.md) identifies 192 out of 512 entries with a protected mixed derivative and derives a [lower bound on the difference of squared frequencies](../PhysicsCAS/Hessian.lean). The [five small mixing estimates](../reports/hessian/axes.svg) use the original model without extra diagonal corrections.

[Twins](twins.md) finds models with equal small oscillation spectra for every smooth symmetric potential. [Study 102](../research/102-twins.md) separates two such models at degree six, proves the [sign of the full periodic energy difference](../reports/twins/twins.svg) and [bounds the discrepancy in clock ratios](../reports/twins/late.json) below $3.28\cdot10^{-29}$ over 7200 days at matched parameters.

[Deform](deform.md) inverts the Taylor coefficients of a single periodic Casimir energy at equal radii. For linear variations of $n$ log radii, orders through $n$ suffice, up to permutation. [Study 103](../research/103-deform.md) proves a uniform sign bound, derives the sharp inverse exponent $1/n$ and runs [two blinded grid tests](../reports/deform/deform.svg). Lean verifies [real moment stability](../PhysicsCAS/SortedMoments.lean) and [parts of the coefficient argument](../PhysicsCAS/Deform.lean).

[Valley](valley.md) synthesizes polynomial potentials whose global minima form a prescribed compact torus. [Study 104](../research/104-valley.md) gives separate integer tests for a normal mass gap and for a single orbit. It finds quartic and sextic stabilizers across [four catalogues](../reports/valley/controls.json), proves a permutation obstruction and computes the leading departure at nonzero velocity. [Lean](../PhysicsCAS/Valley.lean) verifies parts of the argument.

[Escape](escape.md) searches for collapsing cycles at fixed volume. [Study 105](../research/105-escape.md) proves a sharp global upper bound on the rectangular Epstein series with exponent $p>n$. For a negative tower plus $A\sum_i e^{-p h_i}$, the exact threshold for boundedness is the undeformed series in dimension $n-1$ at the same exponent divided by $n-1$. [Lean](../PhysicsCAS/Escape.lean) verifies sufficiency and necessity. An [exact matrix game](../reports/escape/escape.svg) detects joint instabilities missed by single-axis tests.

[Facet](facet.md) compares rays from the equal-radius point with arbitrary escape paths. [Study 106](../research/106-facet.md) proves that for a rectangular negative Epstein term plus positive diagonal inverse powers at the same exponent, the thresholds agree exactly when the cheapest $n-1$ coefficients are equal. Lean checks [existence of separating parameters](../PhysicsCAS/Separation.lean) and [an explicit four-axis example](../PhysicsCAS/HiddenEscape.lean) without numerical hypotheses.

[Barrier](barrier.md) follows a minimum and a saddle at fixed flux in the [De Luca, Silverstein and Torroba model](https://arxiv.org/abs/2612.30255). [Study 107](../research/107-barrier.md) reproduces the original barrier, computes a mixed response with an independent 65-digit check, and continues two operators together to a [formal merger curve](../reports/barrier/barrier.svg). The extrapolated merger lies outside a small-perturbation calculation. [Lean](../PhysicsCAS/Barrier.lean) checks a fixed-path criterion and local identities. The multi-field branch is numerical.

[Flux](flux.md) tests quantised sectors in the [twist-four example](https://arxiv.org/abs/2612.30255). [Study 108](../research/108-flux.md) finds a local minimum at about $1.64521881051\times10^{-36}M_4^4$ between two levels of the authors’ single-flux scan. The [period note](../research/notes/flux-periods.md) gives a conditional extension of the graph argument. The [local verification](../research/notes/flux-verification.md) includes the infinite sum and eleven mean fields. It leaves corrections in the new sector open.

[Dilation](dilation.md) searches for a direction that cancels unknown powers in the second variation. [Study 109](../research/109-dilation.md) gives a [Lean proof](../PhysicsCAS/Dilation.lean) of $3/4<a/\ell_B<1$ at any nonnegative local minimum of the leading twist-four potential. It bounds the wall coupling in the unwarped action convention. A [quantised example](../reports/dilation/small.json) has positive vacuum energy about $6.145\times 10^{-39}M_4^4$, sensitive to uncomputed corrections. The results cover this model and do not establish scientific priority.

[Matching](matching.md) encloses inverse branches at fixed vacuum energy and gauge coupling. [Study 110](../research/110-matching.md) finds four distinct Planck scales and opposite local responses in the continuous relaxation. All four neighbourhoods exclude admissible fluxes. [Retuning on the lattice](../reports/matching/back.json) lowers the positive energy by a factor above 90 with a change below 0.05% in the squared gauge coupling. See the [verification note](../research/notes/matching-verification.md) for the numerical and formal parts of the argument.

[Comparison with the census by Guleryuz](../solved/frontier-111.md) finds all 33 distinct positive quantised sectors of studies 108–111 in [the published data](https://arxiv.org/abs/2612.43543v1). The [comparison script](../research/frontier_overlap.py) checks inclusion of every energy interval. Our tests of the relations between the observables are separate from this replication.

[Isotone](isotone.md) tests a single monotone map when every column has interval uncertainty. A [Lean theorem](../PhysicsCAS/Isotone.lean) reduces feasibility for each orientation to pair comparisons in arbitrary finite dimension. The [proof and algorithm](../research/notes/isotone-boxes.md) include the endpoint rule for relative errors. [Study 111](../research/111-isotone.md) excludes every coordinatewise monotone dependence of the gravitational scale on energy and coupling in four quantised sectors. Nonmonotone maps and additional observables remain possible.

[Rescale](rescale.md) finds every minimum-cost set of exceptions to a rational system of scaling equations. [Study 112](../research/112-rescale.md) proves a [strict sign for the deviation](../PhysicsCAS/FluxMonotone.lean) from [Guleryuz’s leading scaling law](https://arxiv.org/pdf/2612.43543#page=8). Along a smooth stationary branch at fixed $xy$ and $Gy$, $V/y^{14}$ decreases strictly for positive $y$, even at negative energies. A [separate finite trial](../PhysicsCAS/Rescale.lean) can reach negative energy in another quantised sector without guaranteeing a stationary endpoint.

[Ceiling](ceiling.md) searches for rational subdivisions certifying signs of homogeneous polynomials. [Study 113 in English](../research/notes/ceiling-en.md) improves [Guleryuz’s bound (3.9)](https://arxiv.org/pdf/2612.43543v1#page=10) to $9653V<100\mathcal D$ in the leading potential. The [Lean proof](../examples/ceiling/edge.lean) covers positive minima of both the ten-field slice and the eleven-field potential, with [convergence of the full winding sum](../PhysicsCAS/LatticeSum.lean).

[Ratio](ratio.md) optimises linear ratios subject to one or two strict homogeneous tests. [Study 114 in English](../research/notes/ratio-en.md) proves $104V<\mathcal D$ in the same leading potential. The [formal proof](../examples/ratio/demo.lean) separates the physical bound from sharpness for the two cubics.

[Tradeoff](tradeoff.md) finds sharp conditional extrema of rational observables. [Study 115 in English](../research/notes/tradeoff-en.md) bounds the wall coupling and Planck scale in terms of the vacuum energy and internal lengths. The [proof](../examples/tradeoff/demo.lean) is independent of [the comparison with 18,379 tabulated minima](../reports/tradeoff/census.json).

[Rosen](rosen.md) selects a single internal measurement to separate competing polynomial responses. [Study 116 in English](../research/notes/rosen-en.md) constructs three Einstein–Maxwell waves with identical neutral endpoint data and a [unique optimal phase up to reflection](../examples/rosen/demo.lean).

[Beams](beams.md) minimizes the longest gap left by a fixed set of observing windows and additional point measurements. [Study 118](../research/notes/beams-en.md) constructs arbitrarily weak vacuum and electromagnetic waves with identical neutral scattering and no conjugate cuts on the slab. [One diagonal light ray](../PhysicsCAS/BeamDiagonal.lean) distinguishes the pure alternatives exactly when the prescribed sampling set is dense, assuming fixed axes and exact data.

[Edges](edges.md) finds the first possible and the first guaranteed scale from independent interval data. [Study 119](../research/notes/edges-en.md) proves that the plane-wave construction works for precisely the positive integers $n\ge3$ when $0<\varepsilon\le1$. The [symbolic real threshold](../PhysicsCAS/EdgeThreshold.lean) is unconditional. Its [numerical enclosure](../examples/edges/under.lean) assumes specific integral bounds.

[Pulses](pulses.md) finds all strict elliptic traces that satisfy simultaneous matrix power constraints. [Study 117](../research/notes/pulses-en.md) constructs smooth vacuum and electromagnetic waves with identical neutral scattering between flat regions. A [single internal Ricci measurement](../PhysicsCAS/PulseStrength.lean) separates the two.

[The December replays](../research/notes/december-replay.md) cover vacuum collapse, focusing and gravitational entanglement. In the [collapse application](../research/notes/december-curvature.md), stronger winding lemmas inside the proof provide the directions and growth needed for robust sampling of the Kretschmann scalar and its oriented companion. The [standalone question](../research/december/CurvatureSpec.lean) concerns one null and one timelike trajectory per development in an open family. It gives no observing clock or remote detector.

[Sampling](../research/notes/robust-sampling.md) computes the sharp relative noise cutoff for rejecting exact polynomial laws on a pair of readings. It gives a lower bound for all datasets and a sufficient budget on a path reaching arbitrarily large radii along each ray. [A quartic input](../examples/sampling/quartic.toml) and [an exact endpoint](../examples/sampling/edge.toml) are part of the [replay](../scripts/sampling).

[The full error range](../research/notes/scalar-envelope.md) at fixed $P=\|Q\|_F^2$ and $m=\operatorname{tr}(Q^2)$ is $[0,P/2-|m|/4]$ when $P\ge|m|$. The [summary mode](../examples/gain/intervals.toml) accepts exact or interval readings. It decides precisely when more measurements are needed to tell an admissible tensor from an inadmissible one for the specified tolerance.

[The half-power bound](../research/notes/half-power.md) extends the estimate to all complex trace-free symmetric matrices of size three. The largest relative error for one square is $1/\sqrt2$. [Equality](../PhysicsCAS/HalfTrace.lean) requires both normality and a vanishing trace of the square. The [parameter solver](../physics_cas/paramfit.py) reconstructs determinant identities from [rational tables](../examples/half/). [Lean](../PhysicsCAS/HalfFit.lean) checks their general form.

[Nearest single copy](../research/notes/nearest-copy.md) recovers seven cubic constraints from a trace-free symmetric square, certifies both implications in Lean and computes the sharp Frobenius error for a background plus an aligned null wave. [Sixteen examples](../examples/workflow/copies.toml) include false positives for scalar tests and a second experiment on the size of the two field components. The latter has a [conditional application](../research/december/CurvatureFields.lean) to the collapse theorem.

## Discovering laws from measurement tables

~~~sh
uv run --locked python -m physics_cas scaling examples/scaling/orbits.toml
uv run --locked python -m physics_cas scaling examples/scaling/galaxies.toml --sample research/data/sparc_bounds.txt
uv run --locked python -m physics_cas scaling --audit reports/scaling/galaxies.json
scripts/scaling --replay
~~~

[Scaling](scaling.md) enumerates implicit power laws from variable dimensions and complexity limits. It intersects exact coefficient intervals, selects withheld measurements by their worst-case ambiguity and exports tangent flows to `lab`. In [study 029](../research/029-scaling.md) five of 213 candidates fit the 14 SPARC bins under the stated tolerance. The preferred low-acceleration slope changes with the search space. Separate counts on individual observations illustrate the cost of requiring one coefficient to fit both representations. The two tables share a source. These counts have no likelihood interpretation.

## Transferring a law across systems

~~~sh
uv run --locked python -m physics_cas universal examples/universal/central.toml --json build/source.json
uv run --locked python -m physics_cas universal --transfer build/source.json --target examples/universal/target.toml
uv run --locked python -m physics_cas universal --audit reports/universal/rotation.json
scripts/universal --replay
~~~

[Universal](universal.md) learns a formula and a coefficient on whole training systems and freezes both for transfer. Each new system can adjust its calibration within the specified bounds. On synthetic circular orbits the recovered inverse-square relation transfers from gravity to electrostatic attraction and fails for an oscillator. The mapping of force parameters to the input columns is supplied.

In [study 030](../research/030-universal.md), the selected law covers 22 of 36 training galaxies and 60 of 96 held-out galaxies at the chosen tolerance. A separate pooled optimization allows **any nondecreasing response** and one gain per galaxy. Its exact maximum is 95 of 132 galaxies under the stated bounds. These are deterministic feasibility results sensitive to the assumed errors and stellar masses. Python checks the subset certificate. Lean checks supporting lemmas and numerical inequalities.

## Finding missing terms

~~~sh
uv run --locked python -m physics_cas repair examples/repair/orbits.toml --metric u b --export build/flow.toml
uv run --locked python -m physics_cas lab build/flow.toml
uv run --locked python -m physics_cas repair examples/repair/blind.toml --json build/blind.json
uv run --locked python -m physics_cas repair --resume build/blind.json --read DD8.A14=770859195701.8 --read DD8.A15=770859252849.5
scripts/repair --replay
~~~

[Repair](repair.md) freezes the specified terms of an equation and finds every minimum-size correction in a finite library. It handles an unknown common offset per series, computes exact prediction intervals and selects a discriminating observation before seeing its value. Use `--audit` to verify a JSON report without solving the optimization problems again.

In [study 032](../research/032-repair.md), synthetic massive orbits recover the Reissner–Nordström metric within a one-function ansatz. A modified dataset predicts its own light rays equally well but fails the metric test. Lean verifies the compatibility criterion and the integral of the recovered flow. On measured hydrogen doublets six candidates survive. Deuterium 8D selects one under the chosen hard bounds. Allowing a continuous angular shift admits three integer mass exponents. This sensitivity limits the physical interpretation.

## Designing a null test

~~~sh
uv run --locked python -m physics_cas resolve examples/resolve/shell.toml --json build/shell.json
uv run --locked python -m physics_cas resolve --resume build/shell.json --read low=0.0944 --read wide=0.2744
uv run --locked python -m physics_cas resolve --audit reports/resolve/drift.json
scripts/resolve --replay
~~~

[Resolve](resolve.md) eliminates shared nuisance parameters and bounds ratios of affine observables. It chooses a set of instruments within a budget, minimizing the largest effect that could still produce the same readings as a zero-effect model. A pair of feasible worlds certifies the detection limit. The solver can also import a support from `repair` and check all metric constraints simultaneously with uncertain coefficients.

[Study 033](../research/033-resolve.md) uses two synthetic particle orbits and two selected light probes to distinguish species-dependent coupling from a common metric. An unknown offset changes the optimal plan. A separate calculation with published lunar ranging, laboratory and Cassini estimates exposes an assumption needed to constrain post-Newtonian nonlinearity. The hard bands yield conditional results, with no evidence for an additional force.

## Testing a field without fixing its formula

~~~sh
uv run --locked python -m physics_cas profile examples/profile/scalar.toml
uv run --locked python -m physics_cas profile --isolate reports/profile/ngc.json --shape 2 --json build/two.json
uv run --locked python -m physics_cas profile --audit build/two.json
scripts/profile --replay
~~~

[Profile](profile.md) links independent local experiments from `resolve` to a continuous field with shared calibration parameters. It compares shape classes, projects held-out observations and checks joint feasibility. Use `--isolate` to extract an inclusion-minimal subset that forces the same optimal tolerance.

[Study 034](../research/034-profile.md) tests a synthetic composition signal and, separately, mass profiles on [SPARC](https://astroweb.case.edu/SPARC/) rotation curves. Of 132 galaxies, 39 admit nonincreasing density but exclude nonincreasing radius times density under specified hard bounds. This conditional test does not identify a central core. [Lean](../examples/profile/ngc.lean) verifies a two-row lower bound for NGC 3109. Python verifies attaining profiles and the [survey](../reports/profile/summary.json).

## Replaying reports across studies

~~~sh
uv run --locked python -m physics_cas replay --json reports/feedback/exact.json reports/passive/opened.json reports/drive/training.json
~~~

The batch command selects the solver by the versioned `format` field and reruns it from the inputs in each report. It returns a nonzero exit code if any report fails. Use the study scripts to check raw inputs and aggregate tables, and the individual solver commands for Lean.

## Recovering model families under bounded errors

~~~sh
uv run --locked python -m physics_cas enclose examples/enclose/gaps.toml
uv run --locked python -m physics_cas enclose examples/enclose/desi.toml
uv run --locked python -m physics_cas enclose examples/enclose/joint.toml
scripts/enclose --replay
~~~

[Enclose](enclose.md) propagates shared measurement errors through linear equations, searches sparse supports and separates outer bounds from verified examples. [Study 039](../research/039-enclose.md) recovers two competing hidden-field families from noisy records. A separate test on six DESI DR2 bins [compares radial and transverse distances](../reports/enclose/comparison.svg). The resulting thresholds apply to a finite set of powers, flat geometry and componentwise error bounds. No statistical significance is inferred.

## Reproducible workflows and spatial field equations

~~~sh
uv run --locked python -m physics_cas workflow examples/workflow/fields.toml --through invariants --json build/before.json
uv run --locked python -m physics_cas workflow examples/workflow/fields.toml --resume build/before.json --json build/after.json
uv run --locked python -m physics_cas replay build/after.json
scripts/workflow --replay
scripts/waves --replay
~~~

[Workflow](workflow.md) connects the engines through named steps. Each step runs a solver, opens observations, transfers a model or joins earlier branches. The next file is read only after the preceding steps and their optional acceptance criteria pass. A completed JSON report embeds all inputs. Replay checks reproducibility, without establishing data provenance.

[Waves](waves.md) infers a polynomial spatial operator from controlled initial profiles, searches sparse supports, bounds coefficients over the full feasible family and tests new trajectories. In [study 040](../research/040-waves.md) a [finer grid](../reports/waves/comparison.svg) rules out a spurious fourth-order term inferred on a single grid. The coupled-wave data are synthetic. The action and the two conserved quantities at one mode apply to a selected representative.

## Clocks and free fall in different internal states

~~~sh
uv run --locked python -m physics_cas levels examples/levels/example.toml
uv run --locked python -m physics_cas levels --resume reports/levels/rubidium.json --read examples/levels/bragg.toml
scripts/levels --replay
~~~

[Levels](levels.md) searches for identities among ratios of linear measurements. It preserves the mean-acceleration denominator of each Eötvös ratio, predicts sharp intervals and identifies conflicting inputs. [Study 068](../research/068-levels.md) checks three published rubidium experiments. The clock projection assumes a common local law for rest energies. The measurements allow zero differential acceleration.

## Which part of an unknown source response can we measure?

~~~sh
uv run --locked python -m physics_cas orbit examples/sourcefit/separated.toml
uv run --locked python -m physics_cas orbit --resume reports/sourcefit/plan.json --read examples/sourcefit/diverse_read.toml
scripts/sourcefit --replay
~~~

The [release option](orbit.md#неизвестные-коэффициенты-источников) lets several sources share uncertain charge coefficients. The solver searches for combinations invariant under translations in the enlarged parameter space. It projects the feasible models back onto the original coefficients, including zero factors and unattained limits. Use `more` to open new probes and `tested` to check targets jointly.

In [study 067](../research/067-sourcefit.md), seven exact simulated free-fall readings determine [a product](../reports/sourcefit/product.svg). The two factors remain ambiguous. With two candidate source corrections even a clock reading can leave different explanations. The [design step](../reports/sourcefit/plan.json) selects an additional hypothetical source that distinguishes them. The published free-fall data allow zero signal.

## Choosing which noisy measurement to repeat

~~~sh
uv run --locked python -m physics_cas orbit examples/remeasure/toy.toml
uv run --locked python -m physics_cas orbit --replay reports/remeasure/plan.json
scripts/remeasure --replay
~~~

The [interval solver](orbit.md#совместные-погрешности) accepts `bands` on previous observations and new probes of a shared scalar interaction. It distinguishes outer enclosures from inner intervals realized by explicit models. Repeated response patterns across sources yield algebraic prediction formulas with a denominator check. The `repeat` stage ranks single remeasurements by guaranteed bounds on their worst-case error.

[Study 066](../research/066-remeasure.md) identifies a unique choice among seven simulated measurements before revealing a more precise reading. Remeasuring the solar Ti−TA6V contrast [reduced the prediction width by a factor of 11.4](../reports/remeasure/resolution.svg). This comparison assumes a hypothetical solar charge perturbation and idealized error bounds. The four published free-fall bands remain compatible with zero coupling.

## Finding distinct models with identical readings

~~~sh
uv run --locked python -m physics_cas orbit examples/orbit/spin.toml
uv run --locked python -m physics_cas workflow examples/workflow/orbit.toml
scripts/orbit --replay
~~~

[Orbit](orbit.md) recovers affine generators of parameter symmetries for polynomial observations, computes their Lie brackets and checks discrete sign changes. A separate inverse solver for a shared scalar interaction reconstructs admissible couplings when exact data determine the relative source strengths.

In [study 065](../research/065-orbit.md), [two local actions](../reports/orbit/materials.json) give the same free-fall signals for every material in the assumed model and opposite clock responses. An artificial perturbation of the solar charge removes the affine symmetry. A nonlinear ambiguity still survives for two sources. A [third source](../reports/orbit/resolution.svg) resolves the prediction in a synthetic test with six exact prior readings. The reported precision threshold is conditional on those inputs.

## Designing experiments with shared coefficient errors

~~~sh
uv run --locked python -m physics_cas calibrate examples/calibrate/toy.toml
uv run --locked python -m physics_cas workflow examples/workflow/calibrate.toml
scripts/calibrate --replay
~~~

[Calibrate](calibrate.md) models each shared nuisance parameter as a rank-one perturbation of a response matrix. It computes exact conditional prediction sets and the sharp worst-case error of each fixed measurement plan. A second search constructs observable combinations that agree with the target at nominal calibration.

In [study 064](../research/064-calibrate.md), including isotope masses changes the best two material pairs. Varying one common nuclear coefficient introduces an exact ambiguity in the assumed free-fall model. The [report](../reports/calibrate/uncertain.json) gives a measurable combination and [two witnesses](../reports/calibrate/controls.json) with different clock responses. These are conditional statements about identifiability. The data allow zero coupling.

## Predicting across sources of unknown strength

~~~sh
uv run --locked python -m physics_cas coherence examples/coherence/triangle.toml
uv run --locked python -m physics_cas coherence examples/coherence/menu.toml
uv run --locked python -m physics_cas workflow examples/workflow/coherence.toml
scripts/coherence --replay
~~~

[Coherence](coherence.md) derives identities across several experiments that share an unknown response direction. It computes exact prediction intervals for arbitrary signed source strengths, including zero. One plan maximizes generic predictability. A second optimizes the worst error over all possible readings at the given precision.

In [study 063](../research/063-coherence.md), a cubic identity relates measurements toward Earth, the Sun and the Galactic center to a solar clock response. The hard bounds still allow every clock value in this three-component model. A [comparison of 46 designs](../reports/coherence/plans.svg) selects two solar free-fall probes for a hypothetical precision. No nonzero coupling is required by these data.

## Revising a rejected model and testing a new transition

~~~sh
uv run --locked python -m physics_cas revise examples/revise/gravity.toml
uv run --locked python -m physics_cas workflow examples/workflow/revise.toml
scripts/revise --replay
~~~

[Revise](revise.md) fits a shared polynomial correction as the difference of a function at the endpoints of each transition. It minimizes the largest relative change, finds the shortest formulas at the optimum, and propagates their full prediction intervals. The charged-particle control recovers the missing product $(N-1)(\gamma-1)$ on synthetic inputs. In [study 062](../research/062-revise.md), an explicit quadratic function leaves five ytterbium transitions unchanged while shifting a sixth by an arbitrary amount. With minimum support, four of [13 distinct forecasts](../reports/revise/transfer.svg) overlap the held-out interval. All fail if the training tolerance must also hold on the new transition. This retrospective result depends on the feature map, background rank and hard bounds.

## Choosing measurements from joint predictions

~~~sh
uv run --locked python -m physics_cas campaign examples/campaign/joint.toml
uv run --locked python -m physics_cas workflow examples/workflow/campaign.toml
scripts/campaign --replay
~~~

[Campaign](campaign.md) accepts convex prediction sets or a table of latent signals with several withheld readings along parallel directions. It finds the cheapest test for each distinguishable hypothesis and a batch minimizing the largest number of models that could explain a common readout. The [triangle example](../examples/campaign/triangle.toml) has pairwise overlap without a three-way overlap. Further readings update the feasible sets and the budget.

In [study 061](../research/061-campaign.md), two atomic calculations give overlapping marginal predictions for two ytterbium isotope shifts. With the 436 nm statistical widths scaled by 1.2 and a redundant sum constraint, [a linear combination](../reports/campaign/contrast.svg) with weights 1 and $-6/11$ separates the predictions. A determinant calculation agrees exactly with the optimum of the joint design problem. Both models fail the retrospective test on published shifts. These conclusions depend on the hard bounds and restricted background.

## Inferring a common signal in the presence of unknown backgrounds

~~~sh
uv run --locked python -m physics_cas latent examples/latent/control.toml
uv run --locked python -m physics_cas workflow examples/workflow/latent.toml
scripts/latent --replay
~~~

[Latent](latent.md) searches for a separable contribution to a matrix of measurements with an unknown background of rank below the number of channels. It generates candidate polynomials, predicts a withheld reading and checks the surviving models when that reading becomes available. Linear transformations of raw measurements preserve shared errors within a row. The [synthetic example](../examples/latent/control.toml) separates $q^2$, $qv$ and $v^2$ with one reading.

[Study 060](../research/060-latent.md) applies the same solver to published ytterbium isotope shifts. With a mass term, two free nuclear profiles and hard intervals at the quoted uncertainties, the electronic response vector for a hypothetical mediator of mass $1~\mathrm{eV}/c^2$ requires a minimum componentwise relative tolerance of about 3.6547% across four transitions. An independent [determinant calculation](../research/latent_corners.py) agrees exactly. A [fifth transition](../reports/latent/infer.json) constrains another electronic coefficient if the first four may each vary by 4%. These conditional compatibility bounds establish neither statistical significance nor evidence of a new force.

## Reconstructing interactions from total intensities

~~~sh
uv run --locked python -m physics_cas intensity examples/intensity/two.toml
uv run --locked python -m physics_cas workflow examples/workflow/intensity.toml
scripts/intensity --replay
~~~

[Intensity](intensity.md) searches for common real polynomial interactions that produce identical summed helicity intensities. It selects a new measurement and recovers the coefficients from exact finite grids. A separate interface turns pairs of squared norms of affine signals into exact linear constraints under a shared unrestricted offset when the quadratic terms cancel.

[Study 059](../research/059-intensity.md) gives a sharp mass count in this model. For spin two the first ambiguity with two distinct positive masses occurs at weight 11. A third mass [separates the pair](../reports/intensity/helicity.svg). In a smaller four-parameter family, 12 of 16 noisy synthetic readings suffice to bound one coupling even with a faulty lab. The same data exclude all products in the chosen class. The general weight bound is analytic. Lean checks polynomial uniqueness under a specified matrix condition, concrete witnesses and selected inequalities.

## Testing a relation between gravity and electromagnetism

~~~sh
uv run --locked python -m physics_cas amplitude examples/amplitude/gravity.toml
uv run --locked python -m physics_cas workflow examples/workflow/amplitude.toml
scripts/amplitude --replay
~~~

[Amplitude](amplitude.md) reconstructs four-point functions from scalar exchange residues and Ward identities. It finds the lowest required order of the third pole and resolves local interactions by helicity and mass. An inverse solver tests whether two photon amplitudes with polynomial corrections can reproduce a given gravitational amplitude with a fixed kinematic prefactor.

[Study 058](../research/058-amplitude.md) recovers the known minimal factorization and constructs an interaction that mimics it at every energy and angle for one scalar mass. A second mass rules out even two distinct common photon factors for this example. A [synthetic test](../reports/amplitude/transfer.svg) excludes all such products within a four-parameter family despite one faulty lab. The calculation assumes signed helicity amplitudes and common coefficients across species. It makes no claim of physical unification or scientific priority.

## Choosing experiments when a whole series may fail

~~~sh
uv run --locked python -m physics_cas workflow examples/workflow/resilient.toml
uv run --locked python -m physics_cas resilient --audit reports/resilient/desi.json
scripts/resilient --replay
~~~

[Resilient](resilient.md) explores sparse laws with bounded errors and a shared limit on faulty groups across past and future measurements. Each competing explanation can adjust its parameters and reject its own set of sources. The planner finds the cheapest fixed set of probes that guarantees identification of the structure or a target precision. Reports include ambiguous pairs and certificates for the surviving bounds.

[Study 057](../research/057-resilient.md) uses four synthetic wave measurements to bound an interaction despite one arbitrary error and unknown normalization. A separate [shape test](../reports/resilient/expansion.svg) uses six DESI DR2 radial BAO distances. With a specific restriction on the growth of the second derivative, the sign of the present acceleration survives dropping any one row at the stated tolerances. Widening them by 25% admits a curve with zero present acceleration. The calculation treats published uncertainties as hard bounds and carries no statistical significance claim.

## Identifying interactions by pulse arrival times

~~~sh
uv run --locked python -m physics_cas collision examples/collision/infer.toml
uv run --locked python -m physics_cas workflow examples/workflow/collision.toml
scripts/collision --replay
~~~

[Collision](collision.md) solves the formal plane-wave scattering problem over the rationals. It selects pulse polarizations and longitudinal backgrounds, subtracts lower-order scattering and infers an action from amplitude coefficients of the outgoing energy centroid. With no background, 36 of 102 hidden degree-eight modes for three fields remain invisible. The planner supplies the missing measurements.

[Study 056](../research/056-collision.md) recovers a four-parameter law from synthetic magnetic-background timings and [predicts an electric-background signal](../reports/collision/delay.svg). In the specific family of study 055, positivity of a sixth-order timing coefficient for all sufficiently small nonzero backgrounds has the same threshold as weak-field causality. This concerns a coefficient in a formal expansion. The leading delay is positive on both sides of the threshold. The PDE derivation remains analytical and scientific priority is unestablished.

## Discovering hidden nonlinear interactions

~~~sh
uv run --locked python -m physics_cas hidden examples/hidden/three.toml
uv run --locked python -m physics_cas workflow examples/workflow/hidden.toml
scripts/hidden --replay
~~~

[Hidden](hidden.md) constructs polynomial interactions that leave the aligned density, gradient and Hessian unchanged. It plans nonlinear measurements, tests propagation on weak nonparallel backgrounds and can infer a correction from a symmetry requirement.

[Study 055](../research/055-hidden.md) derives local rigidity for two fields with the Maxwell aligned law under a weak-field causality assumption. For three fields, a [degree-ten interaction](../reports/hidden/repair.json) preserves all aligned linear data and satisfies a uniform cone bound near vacuum. The minimal degree proof applies to the specified even polynomial class. Data are synthetic. The general argument is analytical, with selected steps and numerical certificates checked in Lean. Priority has not been established.

## Which measurement distinguishes theories with identical wave speeds?

~~~sh
uv run --locked python -m physics_cas polar examples/polar/four.toml
uv run --locked python -m physics_cas workflow examples/workflow/polar.toml
scripts/polar --replay
~~~

[Polar](polar.md) describes all admissible transverse linear responses, predicts the full set of replies and updates it after each measurement. It computes the sharp worst-case operator error for a finite menu of probes and the optimum with unrestricted directions.

[Study 054](../research/054-polar.md) constructs a circle of two-field actions analytic near vacuum with the same spherical metric family and wave speeds on every aligned background. A single calibrated local probe with a full vector reply identifies the transverse response at a nonzero state. The [experiment](../reports/polar/design.svg) uses synthetic data. The general argument is analytical, with selected steps and numerical witnesses checked in Lean. Priority has not been established.

## A common constitutive law for an entire family

~~~sh
uv run --locked python -m physics_cas atlas examples/atlas/common.toml --verify
uv run --locked python -m physics_cas workflow examples/workflow/atlas.toml
scripts/atlas --replay
~~~

[Atlas](atlas.md) recovers the aligned Hamiltonian from a rational metric family or fits an even polynomial to calibrated charge profiles. It designs a minimal set of additional profiles in the chosen basis and tests held-out geometries without refitting. It computes the lowest possible maximum squared angular wave speed across compatible local theories.

[Study 053](../research/053-atlas.md) derives the bound for several Abelian fields with positive quadratic energy. Two smooth local actions generate the same open family of spherical metrics yet predict different spectra. A two-field example exhibits an [excluded interval of charge ratios](../reports/atlas/bound.svg). The data are synthetic. The general result is analytical and its novelty has not been established. Lean checks selected algebraic steps and compiled examples.

## Testing coupled waves and reconstructing a magnetic source

~~~sh
uv run --locked python -m physics_cas causality examples/causality/hidden.toml
uv run --locked python -m physics_cas causality examples/causality/recover.toml --verify
scripts/causality --replay
~~~

[Causality](causality.md) computes local wave speeds from a density for one to four Abelian fields in two to four spatial dimensions. It solves Gauss constraints and cross-checks the determinant against a first-order evolution system. It can certify a global bound over directions at one point or return an exact violating direction. Inconclusive scans are labelled `unresolved`.

[Study 052](../research/052-causality.md) derives a local source criterion for a static spherical metric with a single lapse function in four dimensions. The proof assumes radially aligned Abelian fields, a derivative-free Lorentz-invariant density and strictly positive quadratic field energy. A single magnetic field suffices whenever the criterion holds. In the fixed-radius circle geometry of 051, even angular waves with zero fibre momentum violate the metric bound for any finite number of such fields with positive electric kinetic energy. Lean covers conditional algebra and compiled samples. The general argument and its priority require independent review.

## Distinguishing actions that share entire families of solutions

~~~sh
uv run --locked python -m physics_cas extend examples/extend/scalars.toml --verify
uv run --locked python -m physics_cas extend examples/extend/outside.toml --json build/theory.json
uv run --locked python -m physics_cas extend --resume build/theory.json --read examples/extend/new.toml
scripts/extend --replay
~~~

[Extend](extend.md) reconstructs a polynomial density from values and partial derivatives on rational curves. It returns the entire affine family within the degree bound and a minimal set of scalar derivative measurements that distinguishes its members.

[Study 051](../research/051-extend.md) applies this engine to a charged de Sitter exterior lifted on a spacelike circle of constant radius. Two nonlinear electromagnetic actions reproduce the same background with positive local quadratic field energy. [Their wave speeds differ](../reports/extend/cones.svg). In the specified single-field ansatz, positive electric kinetic energy and real angular speeds force a characteristic speed above $\sqrt{8}c$ along the circle near the cosmological horizon. These are local predictions of theoretical candidates. The result excludes this class if metric causality is required. The analytical derivation and its novelty await independent review.

## Can electromagnetism be part of an extra dimension?

~~~sh
uv run --locked python -m physics_cas uplift examples/uplift/pair.toml --verify
uv run --locked python -m physics_cas workflow examples/workflow/uplift.toml --through contrast --json build/geometries.json
scripts/uplift --replay
~~~

[Uplift](uplift.md) reconstructs constant gauge kinetic and symmetric Chern–Simons tensors for a specified circle embedding. In the linear horizontal ansatz with positive kinetic energy, uplifting all Einstein–Maxwell solutions with $n$ independent Maxwell fields and zero cosmological constant takes at least $2n-1$ active five-dimensional vectors. For $n=2$, four charge configurations determine all 16 couplings through the five-dimensional equations. This is a theoretical test design.

[Study 050](../research/050-uplift.md) also derives a separate [geometric criterion](../reports/uplift/window.svg) for the complete static exterior of a charged de Sitter black hole with three simple positive horizons. A smooth spacelike torus lift in the four-dimensional Einstein frame satisfying null convergence exists exactly when $q>1$ and $16\lambda\ge q$, with $q=Q^2/M^2$ and $\lambda=\Lambda_4 M^2/3$. The positive case supplies a metric. A suitable dynamical action remains open in this setting. Lean checks the algebraic certificates. The general curvature calculation and global argument are analytical. Novelty has not been established.

## Recovering a shared two-field operator

~~~sh
uv run --locked python -m physics_cas channels examples/channels/axial.toml --verify
uv run --locked python -m physics_cas workflow examples/workflow/channels.toml --through ladder --json build/forecast.json
scripts/channels --replay
~~~

[Channels](channels.md) factors the spectral gap of a real symmetric two-by-two polynomial potential. A calibrated reference point fixes the basis up to a sign. When several realizations fit, the solver proposes a measurement to distinguish them.

[Study 049](../research/049-channels.md) recovers an axial gravitoelectromagnetic system from the master potentials. On the equal-temperature de Sitter family, the [total transmitted power](../reports/channels/comparison.svg) for one canonical input can be predicted from the other input across angular levels. Both outputs are collected. Lean checks the finite sum and error bounds. The large angular momentum decay estimate is analytical.

## Finding maps between wave equations

~~~sh
uv run --locked python -m physics_cas duality examples/duality/nonlinear.toml --json build/maps.json
uv run --locked python -m physics_cas duality examples/duality/blind.toml --verify
scripts/duality --replay
~~~

[Duality](duality.md) finds real local changes of coordinate between polynomial radial wave operators with constant frequency rescaling. A field-degree argument can certify completeness. Otherwise the solver reports the scope of its polynomial search and leaves negative cases unresolved.

[Study 048](../research/048-duality.md) pairs axial gravitoelectromagnetic modes on different Reissner–Nordström–de Sitter backgrounds. Independent radial calculations check a [transmission prediction](../reports/duality/comparison.svg). Within a specified two-channel family, [five consecutive angular matches plus a match at different charge-to-mass ratios](../PhysicsCAS/Duality.lean) determine the known coefficients. Both master variables mix gravity and electromagnetism at nonzero charge. The physical ansatz and the numerical resonance calculation are external to Lean.

## Inferring a shared source with correlated calibration errors

~~~sh
uv run --locked python -m physics_cas index examples/index/trial.toml --json build/trial.json
uv run --locked python -m physics_cas index --resume build/trial.json --read examples/index/open.toml --json build/revealed.json
scripts/index --replay
~~~

[Index](index.md) searches for nonnegative source weights and continuous responses with bounded log slopes. With `calibration`, one unknown response is shared across groups and each group has a single gain. Without it, only the weights are shared. The solver separates feasible witnesses, exclusions and unresolved cases.

[Study 047](../research/047-index.md) uses 2,650 SPARC measurements to screen response shapes. For an exploratory pair of galaxies, [three radii exclude a common coefficient](../examples/index/gap.lean) on a radial term under specified assumptions. An [explicit curve](../examples/index/upper.lean) fits all 23 retained rows with different coefficients. Removing one inner point restores compatibility with equal coefficients.

## Finding both sides of an implicit law

~~~sh
uv run --locked python -m physics_cas implicit examples/implicit/galaxies.toml --json build/before.json
uv run --locked python -m physics_cas implicit --resume build/before.json --read examples/implicit/odd.toml --json build/after.json
scripts/implicit --replay
~~~

[Study 046](../research/046-implicit.md) separates the predictions of frozen coefficients from joint fitting and per-row refitting. In the SPARC example, three bins [rule out a single shared pair](../reports/implicit/comparison.svg) for one candidate. No frozen representative passed all seven held-out bins. A second application to four synthetic cylindrical backgrounds preserves a common profile, calibration and electric fraction.

The [two-limit test](../physics_cas/implicit_limits.py) can exclude infinite ranges of integer powers. For 14 binned means, a fixed rounding convention and a family of trinomials with Newtonian and square-root limits, [Lean certificates](../examples/implicit/threshold.lean) bracket the minimum extra tolerance between 1.080816 and 1.080817. This is a deterministic tolerance for that table and model class. It has no interpretation as a confidence level.

## Inferring a coupling from geometry and testing a new background

~~~sh
uv run --locked python -m physics_cas tube examples/tube/plan.toml --json build/plan.json
uv run --locked python -m physics_cas tube --resume build/plan.json --read examples/tube/mixed.toml --json build/opened.json
scripts/tube --replay
~~~

[Study 045](../research/045-tube.md) reconstructs scalar and electromagnetic couplings from synthetic cylindrical metric profiles. Two pure sectors give the same geometry. Their local optical responses differ. A [held-out reading](../reports/tube/comparison.svg) rejects both and admits a mixed background with an electric fraction of 11/336 in the squared axis amplitude. This fraction is fitted to the reading. The example also constructs a higher-degree rival that agrees at every training point.

[Tube](tube.md) uses rational projections and Bernstein bounds. A [workflow](../examples/workflow/tube.toml) transfers the inferred pure sectors to the covariant solver. Lean verifies [algebraic identities](../examples/tube/reduction.lean) after differentiation and compilation. Input translation, tensor construction and interval propagation remain external.

## Do several fields see the same geometry?

~~~sh
uv run --locked python -m physics_cas optics examples/optics/blind.toml --json build/law.json
uv run --locked python -m physics_cas workflow examples/workflow/optics.toml --json build/experiment.json
scripts/optics --replay
~~~

[Optics](optics.md) infers positive constitutive coefficients using local reflections and propagation times with interval errors. It tests a static diagonal metric shared by a scalar and two electromagnetic polarizations. In [study 044](../research/044-optics.md) a blind search recovers a common factor multiplying the Maxwell density. [Lean](../PhysicsCAS/Optics.lean) gives a sufficient separation criterion for integer exponents. For these synthetic intervals the direction is unique through maximum absolute exponent 90 and a [second realization](../examples/optics/rival.lean) works at 91. The unrestricted positive diagonal response also fits.

A [joint test](../reports/optics/comparison.svg) discriminates three nominated mechanisms using two delays that are uninformative individually. A separate [PVLAS check](../reports/optics/pvlas.json) uses the published birefringence estimate and a hypothetical reference-index interval. Zero splitting remains compatible with the quoted uncertainty.

## Inferring layers from reflected and transmitted power

~~~sh
uv run --locked python -m physics_cas scatter examples/scatter/plan.toml --json build/plan.json
uv run --locked python -m physics_cas scatter --resume build/plan.json --read examples/scatter/read.toml --json build/opened.json
scripts/scatter --replay
~~~

[Scatter](scatter.md) generates profiles from power ratios at normal incidence. It assumes positive weights, equal one-way travel times and no matched exterior pads. Each initial row gives the cosine of the round-trip phase and two exact fluxes, incident and reflected. A known right exterior supplies a static constraint. The [workflow](../examples/workflow/scatter.toml) chooses a probe before opening either control and passes one surviving region to `field` for local equations and currents.

In [study 043](../research/043-scatter.md) one controlled attenuation separates all eight profiles that share a lossless spectrum. An optional [second sweep](../examples/scatter/two.toml) uses exact reflected and transmitted fluxes with a known single-pass power transmission per layer. [Lean](../PhysicsCAS/Scatter.lean) proves uniqueness up to sign for real degree n polynomials with nonzero end coefficients from n + 1 and n distinct cosine nodes in the two Chebyshev spectra. This is an exact-data statement. The [16-layer example](../reports/scatter/comparison.svg) shows how a bounded detector error can conceal a factor of 25 in two interior weights. All data here are synthetic.

## Can a detector distinguish mechanisms without measuring phase?

[Power](power.md) derives a forced response from quadratic actions, adds Rayleigh damping and compares squared amplitudes or phase-sensitive readings. A detector shares a single gain and background across frequencies. Use `via = "power"` on a [workflow join](../examples/workflow/power.toml) to compare several `lab` actions.

In [study 042](../research/042-power.md) all six pairs in a four-frequency menu admit common noisy readings. The solver finds a [three-point rule](../reports/power/comparison.svg) that eliminates a constant background. [Lean](../examples/power/opened.lean) checks opposite signs for two specified model classes with gain at least one half. A separate result guarantees separation at any nine distinct regular squared frequencies with exact data. The forced standing-wave experiment is synthetic.

~~~sh
uv run --locked python -m physics_cas power examples/power/plan.toml --json build/plan.json
uv run --locked python -m physics_cas power --resume build/plan.json --read examples/power/read.toml --json build/opened.json
scripts/power --replay
~~~

## When do two models give the same signal?

[Response](response.md) compares scalar forced responses from `lab` actions, `waves` operators and `feedback` matrices. The [joined workflow](../examples/workflow/response.toml) fixes a common channel, searches for identities and chooses probes that require a single set of nuisance parameters. In [study 041](../research/041-response.md) every individual probe permits both mechanisms. A [joint test at two frequencies](../reports/response/comparison.svg) separates them even after lifting the alternative's upper parameter bounds. The result concerns a synthetic signed response under ideal forcing.

~~~sh
uv run --locked python -m physics_cas workflow examples/workflow/response.toml --through plan --json build/plan.json
uv run --locked python -m physics_cas workflow examples/workflow/response.toml --resume build/plan.json --json build/comparison.json
scripts/response --replay
~~~

## Controlled excitation with an unknown waveform

~~~sh
uv run --locked python -m physics_cas drive examples/drive/training.toml --json build/training.json
uv run --locked python -m physics_cas drive --replay build/training.json --design examples/drive/options.toml --export build/plan.toml
uv run --locked python -m physics_cas drive build/plan.toml --json build/plan.json
uv run --locked python -m physics_cas drive --resume build/plan.json --read examples/drive/readings.toml
scripts/drive --replay
~~~

[Drive](drive.md) reconstructs reciprocal discrete systems excited by a shared scalar pulse. [Study 038](../research/038-drive.md) recovers two hidden-field models that can match every output sample for different finite pulses. A new excitation plus one measurement of the pulse [separates the candidates](../reports/drive/comparison.svg). [Lean](../examples/drive/noisy.lean) verifies an error floor for the compiled test of closed visible dynamics. The studies use synthetic data and calibrated input directions.

## Passive inference from time series

~~~sh
uv run --locked python -m physics_cas passive examples/passive/source.toml
uv run --locked python -m physics_cas passive examples/passive/peak.toml
uv run --locked python -m physics_cas passive examples/passive/dense.toml
scripts/passive --replay
~~~

[Passive](passive.md) bounds linear state dimension without specifying frequencies, fits a common damped mode, and compares delayed observations with unknown initial states. [Study 037](../research/037-passive.md) constructs a hidden-field alternative to a direct coupling. It separately tests the [GWOSC GW150914](https://gwosc.org/events/GW150914/) numerical waveform and the two filtered detector records. [Lean](../examples/passive/peak.lean) proves a uniform error bound for any real second-order recurrence on selected samples. The [window comparison](../reports/passive/comparison.svg) is a deterministic approximation test. It cannot establish evidence for an overtone in noise.

## Directed couplings from calibrated experiments

~~~sh
uv run --locked python -m physics_cas feedback examples/feedback/source.toml --json build/start.json
uv run --locked python -m physics_cas feedback --resume build/start.json --read crossE=-117/16 --read crossG=351/16
uv run --locked python -m physics_cas feedback --replay reports/feedback/exact.json --export build/free.toml
uv run --locked python -m physics_cas lab build/free.toml
scripts/feedback --replay
~~~

[Feedback](feedback.md) enumerates compatible directed graphs for two or three fields, selects a measurement plan under a budget, and bounds future motion. A separate single-channel test accounts for spatial derivatives in the fourth time derivative of a wave. [Study 036](../research/036-feedback.md) uses synthetic data from a chosen representation of charged black hole perturbations. Four graphs share an entire trajectory under common excitation. Two calibrated readings in a different direction [leave one graph](../reports/feedback/comparison.svg). This conclusion depends on the preparation and readout basis. A third field can mediate a response even when the direct coupling vanishes.

## One trajectory for several instruments

~~~sh
uv run --locked python -m physics_cas transport examples/transport/orbits.toml
uv run --locked python -m physics_cas transport examples/transport/broken.toml
uv run --locked python -m physics_cas transport --audit reports/transport/bao.json
scripts/transport --replay
~~~

[Transport](transport.md) integrates triangular affine systems exactly, searches for shared sparse coefficients and identifies which propagated fields are needed for an exclusion. [Study 035](../research/035-transport.md) distinguishes two synthetic light and matter experiments that have identical projected effect intervals.

In a separate test on [DESI DR2](https://arxiv.org/abs/2503.14738), three one-sided bounds suffice under flat FLRW kinematics to require acceleration somewhere in 0 < z < 0.934 and deceleration somewhere in 0.934 < z < 2.330. The [generated Lean proof](../examples/transport/bao.lean) uses hard bands of twice the published marginal errors. The result supplies neither a transition redshift nor a statistical significance or a mechanism for acceleration.

## Discovering the parameter map

~~~sh
uv run --locked python -m physics_cas bridge examples/bridge/ambiguity.toml --json build/alias.json
uv run --locked python -m physics_cas bridge --resume build/alias.json --read electric.both=3
uv run --locked python -m physics_cas bridge examples/bridge/lines.toml
scripts/bridge --replay
~~~

[Bridge](bridge.md) searches for a shared response and local expressions built from different sets of physical variables. In [study 031](../research/031-bridge.md), separate synthetic gravity and electrostatics data recover the two contributions to relative acceleration. Their sum passes four mixed tests. Under a central-force assumption, Lean checks conservation of the four integrals after substitution of masses and charges.

A separate test on hydrogen and deuterium frequencies gives a sharp bound for arbitrary positive products of an atomic factor and a transition factor. At least 1.324842 parts per billion of additional relative tolerance are required under the specified hard intervals. This result concerns separability alone. The experiment does not model the physical corrections needed for a new-force limit.

## Testing finite-range forces

~~~sh
uv run --locked python -m physics_cas exchange examples/spectra/portal.toml
uv run --locked python -m physics_cas exchange examples/spectra/radii.toml
scripts/spectra --replay
uv run --locked python -m physics_cas exchange examples/layered/decca.toml
scripts/layered --replay
uv run --locked python -m physics_cas exchange examples/mixtures/finite.toml
scripts/mixtures --replay
uv run --locked python -m physics_cas exchange examples/transfer/chen.toml
scripts/transfer --replay
uv run --locked python -m physics_cas exchange examples/portals/blind.toml
uv run --locked python -m physics_cas exchange --audit-portals reports/portals/chen.json
scripts/portals --replay
uv run --locked python -m physics_cas exchange examples/structure/nonlocal.toml
scripts/structure --replay
uv run --locked python -m physics_cas exchange examples/probes/pion.toml
scripts/probes --replay
uv run --locked python -m physics_cas exchange examples/relations/pair.toml
uv run --locked python -m physics_cas exchange --audit-relations reports/relations/monopole.json
scripts/relations --replay
uv run --locked python -m physics_cas exchange examples/continuation/physical.toml
uv run --locked python -m physics_cas exchange --audit-continuation reports/continuation/pion.json
scripts/continuation --replay
~~~

The [continuation and kernel tools](continuation.md) invert weighted means on an entire interval, synthesize positive polynomial densities and test predictions with each reading omitted in turn. [Study 028](../research/028-continuation.md) finds two feasible operators for the specified conformal fit. A separate test at the physical pion mass constructs a quartic kernel. Its minimal degree depends on endpoint and slope assumptions. The predicted separation from a single pole requires both DESY readings. Neither calculation establishes a fundamental law.

The [functional relation generator](relations.md) searches compositions of dilations and weighted averages. Each law may fit its own decreasing convex response. [Study 027](../research/027-relations.md) tests 27 such programs on the pion. A secant bound excludes the final monopole candidate under the assumed charge radius, mass range and DESY bands. Three programs still fit a discrete set of points from a conformal parametrization. Neither the statistical significance nor a physical law is established. The audit checks hinge mixtures, continuum certificates and experiment selection without calling the optimizer.

The [partial response solver](probes.md) infers shared poles from individual bilinear observations with bounded calibration errors. [Study 026](../research/026-probes.md) tests a differential relation between the electromagnetic and gravitational form factors of the pion. One candidate fits five published JLab bands and predicts the sixth within its band. A charge-radius test then excludes those fixed coefficients for positive mixtures in the stated mass range. The refit uses all data. The gravitational input is a normalized lattice parametrization with a different pion mass. The comparison gives a conditional consistency test.

The [structure solver](structure.md) infers signed static modes, masses and coupling directions from symmetric response matrices. In [study 025](../research/025-structure.md), six synthetic samples admit an exact six-pole fit. At a withheld momentum every local fit with at most six distinct nonnegative squared masses and no contact term predicts a negative response, even with 1% training tolerances. A single pole with an exponential factor predicts the positive value exactly. This is a test of model discrimination on known inputs. The static data alone cannot identify particle spin or establish a unified theory.

The [shared coupling solver](portals.md) fits the same matter operators across instruments while allowing different gains and backgrounds. [Study 024](../research/024-portals.md) recovers hidden coupling ratios on synthetic data. For a specified scalar pressure drop and two published experiments, a quartic background can absorb a large signal. Restricting the change in that background excludes the tested action family. [Lean](../examples/portals/cap.lean) checks the resulting rational contradictions. A separate certificate checker verifies the search tree without running the optimizer.

The [transfer solver](transfer.md) calibrates a finite-range force on pressure measurements, then predicts the differential force over two other material stacks with the same couplings. [Study 023](../research/023-transfer.md) selects four gaps to eliminate two scalar amplitudes and an unknown offset. [Lean](../examples/transfer/chen.lean) checks a conditional upper limit on the magnitude of the second instrument's gain for a neutron-coupled vector. The test uses explicit simultaneous tolerances and makes no joint confidence claim.

The [mixture solver](mixtures.md) constructs explicit spectra from all samples and checks inequalities over continuous ranges of decay rates. [Study 022](../research/022-mixtures.md) finds how much repulsion could hide a prescribed attractive signal under the same pressure tolerances as study 021. [Lean checks](../examples/mixtures/finite.lean) a necessary lower bound and a two-mode example that satisfies every measurement band. A [synthetic relaxation example](../examples/mixtures/relaxation.toml) includes shared calibration drift.

The [layered solver](layered.md) selects four separations and bounds the change in attractive pressure outside a range window. It allows a free common offset and a single compensating exponential with fixed range. [Study 021](../research/021-layered.md) uses [published measurements](https://arxiv.org/pdf/0706.3283#page=4) for a coated sphere and plate. The [Lean certificate](../examples/layered/decca.lean) proves the numerical bound conditional on simultaneous tolerances. The example makes no joint confidence claim.

The [spectrum solver](spectra.md) searches a parameterized action for exact cancellation, computes masses and residues, and ranks triples of radii under specified errors. [Study 020](../research/020-spectra.md) treats static point sources of identical composition. For a fixed background and one vector mass, exact cancellation by any finite positive scalar mixture at three distinct separations forces cancellation at every separation. [Lean](../PhysicsCAS/Spectra.lean) checks this result and the four-radius variant with an unknown common offset. The [numerical example](../examples/spectra/Three.lean) uses hypothetical tolerances.

## From particle charges to free fall

~~~sh
uv run --locked python -m physics_cas exchange examples/currents/singlets.toml
uv run --locked python -m physics_cas exchange examples/currents/binding.toml
scripts/currents --replay
~~~

The [current solver](currents.md) constructs anomaly equations for an extra abelian gauge symmetry. [Study 019](../research/019-currents.md) recovers distinct right-handed neutrino charges with identical predictions for neutral atoms. The solver distinguishes the branches by their allowed operators. With an assumed scalar mass law it computes all real parameter intervals in which a given coupling strength can be approached. [Lean](../examples/currents/Classification.lean) checks the reduced charge classification. The [generated proof](../examples/currents/binding.lean) checks why only zero Coulomb admixture permits unbounded strength for the chosen bands and charge directions. A second adjustable scalar direction changes that conclusion.

## Generating scalar and vector interactions

~~~sh
uv run --locked python -m physics_cas exchange examples/mediators/recover.toml
uv run --locked python -m physics_cas exchange examples/mediators/robust.toml
scripts/mediators --replay
~~~

The [interaction search](mediators.md) starts with individual charge channels. When a proposed bound fails, it constructs a new coupling direction and repeats the fit. [Study 018](../research/018-mediators.md) recovers two interactions from four synthetic observations and exhibits a cancellation missed by a selection of matter and antihydrogen measurements. A conditional bound holds across two composition intervals given two hypothetical outcomes. [Lean](../examples/mediators/Bound.lean) checks the algebra behind the bounds. The model is static and assumes freely adjustable charges.

## Predicting combinations of readings at a new source

~~~sh
uv run --locked python -m physics_cas exchange examples/network/lunar.toml
scripts/network --replay
~~~

[Study 017](../research/017-network.md) uses the [multi-source solver](network.md) to test a common set of scalar couplings, including signed source mixtures and shared sensitivity factors. Two proposed lunar versus terrestrial free-fall readings are individually unbounded above. The program finds a bounded combination through reciprocity. Its lower bound assumes no extra self-gravity contribution to the lunar ranging signal. Zero new force still fits the data. [Lean](../examples/network/Reciprocity.lean) checks the reciprocal identity and the conditional bounds. The [synthetic controls](../reports/network/controls.json) show how fitting every source pair can miss a global contradiction.

## Reconstructing scalar couplings from composition

~~~sh
uv run --locked python -m physics_cas exchange examples/matter/alloys.toml
scripts/matter --replay
~~~

[Study 016](../research/016-matter.md) fits a shared law for the charges of two sources and their test bodies. The [solver](matter.md) constructs a minimum set of positive scalar modes and identifies future readings that would rule out a single mode even with bounded measurement errors. [Lean](../examples/matter/Bounds.lean) checks strict upper bounds for one and any finite number of modes in the specified two-channel model. Zero response remains compatible with the experimental bands. The two-mode example uses synthetic data.

## Testing one response direction across sources

~~~sh
uv run --locked python -m physics_cas exchange examples/exchange/solar.toml
uv run --locked python -m physics_cas exchange examples/exchange/crossed.toml
scripts/exchange --replay
~~~

[Study 015](../research/015-exchange.md) connects atomic clocks to composition-dependent free fall in a long-range scalar model. The [exchange solver](exchange.md) finds linear relations within each source and bilinear relations across sources, tests for a common direction with arbitrary signed strengths and predicts withheld observables under specified positive strength ratios. The selected experimental bands admit zero response. [Lean](../examples/exchange/Bridge.lean) checks a sharp rejection threshold on a synthetic example.

## Sequential experiments and model generation

~~~sh
uv run --locked python -m physics_cas measure examples/adaptive/spectrum.toml --bounds
uv run --locked python -m physics_cas measure --follow reports/adaptive/spectrum_half.json --read z35=18
scripts/adaptive --replay
~~~

Use `vary` inside a model to generate discrete variants and `bounds` to refit continuous parameters. Set `families = {adaptive=true, two_step=true}` to compute worst-case cost and the critical tolerance for two distinct readings. [Study 014](../research/014-adaptive.md) uses six published radial DESI DR2 observations with deterministic bands and eight hypothetical future probes. Five of twelve generated profiles fit the chosen constraints. At half the assumed future errors, a sequential plan uses two probes and a fixed plan needs three. [Lean](../examples/adaptive/spectrum.lean) verifies the two-probe thresholds for the supplied inequalities, including the upper limit for arbitrary functions of the first readout. The full multi-stage optimizer is checked separately in Python.

## Experiments that distinguish independently fitted families

~~~sh
uv run --locked python -m physics_cas measure examples/families/couplings.toml --bounds
uv run --locked python -m physics_cas measure examples/families/bao.toml --bounds
scripts/families --replay
~~~

[Family comparison](families.md) fits each model to the previous observations with its own unknowns and instrument offsets. It looks for linear combinations of future readings with disjoint ranges, or two fits that give the same readings. The optional `robust=true` setting compares the tolerance to increased future errors among minimum-cost plans.

[Study 013](../research/013-families.md) distinguishes two scalar couplings using synthetic electric fields at two radii. A second experiment uses six published radial DESI DR2 measurements and hypothetical error bounds. Of 56 proposed triples, three distinguish the chosen expansion histories. One still works after a 20% increase in the future errors. These bounds have no joint statistical confidence level. [Lean](../examples/families/bao.lean) checks the supplied inequalities, explicit witnesses and cost implications. The physical assumptions and construction of the enclosures are external.

## Joint parameter inference and model selection

~~~sh
uv run --locked python -m physics_cas measure examples/joint/discovery.toml --bounds
uv run --locked python -m physics_cas measure examples/joint/fall.toml
scripts/joint --replay
~~~

[Joint inference](joint.md) keeps shared unknowns across equations, experiments and calibration offsets. It searches short linear combinations, tests subsets of optional coefficients and ranks future readings by worst-case uncertainty in the chosen target. Coordinate projections cannot be combined independently.

[Study 012](../research/012-joint.md) recovers different minimal coupling laws on two synthetic data sets. It also examines terrestrial and solar free-fall results. [Lean](../examples/joint/Solar.lean) proves when the assumed solar band first restricts the terrestrial region. The chosen error bands carry no joint statistical confidence level.

## Choosing the next measurement

~~~sh
uv run --locked python -m physics_cas measure examples/measure/coupling.toml --json build/start.json
uv run --locked python -m physics_cas measure --resume build/start.json --read electric=12661/100000 --json build/updated.json
scripts/measure --replay
~~~

[Measure](measure.md) propagates bounded uncertainties through rational differential equations from `lab` and `radial`. For a finite set of hypotheses it searches for a minimum-cost subset of measurements that separates every pair, allowing a shared calibration offset. For one continuous parameter it bounds the worst remaining diameter after each possible next measurement. Check `optimal_cost` or `minimax_certified` before claiming optimality.

In [study 011](../research/011-measure.md), a synthetic electric field reading narrows the outer interval for the coupling exponent by a factor of 6.6. With ten times the electric sensor error, a geometric reading wins the initial comparison. Lean checks consequences of supplied interval bounds. The ODE enclosures and optimization run in Python.

## Inferring couplings from the metric

~~~sh
uv run --locked python -m physics_cas radial --infer examples/radial/dyons.json --only balanced --library build/laws.json
uv run --locked python -m physics_cas radial --infer examples/radial/dyons.json --only magnetic --test build/laws.json
~~~

[Radial](radial.md) solves the local static spherical Einstein–Maxwell–scalar equations using exact series. Given the metric coefficients and fluxes, it can reconstruct canonical couplings and propose runnable models. The first command finds two reciprocal couplings. The second tests them without refitting. One fails at fifth order. Add `--order 4` to see both pass.

In [study 010](../research/010-radial.md) the program also recovers an exponential coupling from an independently computed dilaton black hole metric. These tests use exact Taylor coefficients, a monotone scalar with a common orientation and an Einstein-frame metric. Global boundary conditions and measurement noise remain open.

## Testing local equivalence of actions

~~~sh
uv run --locked python -m physics_cas frames --compare examples/compare/dimension.toml --series
uv run --locked python -m physics_cas frames examples/frames/implicit.toml
scripts/frames --replay
~~~

[Frames](frames.md) compares two scalar–tensor–Maxwell actions with rational coefficients near specified scalar values. It allows invertible scalar redefinitions and positive conformal rescalings of the metric while keeping the Maxwell potential fixed. It tests both orientations exactly, independently of the displayed series order.

In [study 009](../research/009-frames.md) two five-dimensional models agree in linear response, yet their canonical Maxwell coefficients first differ by $-15s^4$. A second example recovers the implicit map $x=y+y^2$. The report also classifies canonical profiles as constant, algebraic or transcendental. Lean checks the algebraic steps described in the study.

## Discriminating theories with identical backgrounds

~~~sh
uv run --locked python -m physics_cas compare examples/compare/hair.toml --json build/compare.json
scripts/compare --replay
# After scripts/setup
uv run --locked python -m physics_cas compare --replay build/compare.json --verify
~~~

The [comparison mode](compare.md) checks field solutions in a common chart, restricts observations to timelike observers and selects the smallest number of single-channel readings that separates every distinguishable pair under bounded errors. Its Lean certificates check inequalities throughout closed intervals. The search and its optimality are separate symbolic calculations.

[Study 008](../research/008-response.md) also tests theories sharing all background fields. The linear scalar response identifies only two combinations of the four couplings. A fixed-background displacement reveals which residuals differ at higher orders. These are local equation comparisons, with no claim of observational access or nonlinear stability.

## Geometry and matter with backreaction

~~~sh
uv run --locked python -m physics_cas curved examples/curved/hair.toml --json build/hair.json
scripts/curved --replay
# After scripts/setup
uv run --locked python -m physics_cas curved --replay build/hair.json --verify
~~~

The [curved mode](curved.md) solves for coefficients in a rational metric, a Maxwell potential, a neutral scalar and their couplings. Supply a family of functions in one coordinate chart. The solver matches coefficients, retains algebraic conditions on the parameters and checks the field equations again after substitution. Optional one-dimensional slices locate real zeros and poles and test signs on the intervening intervals.

[Study 007](../research/007-curved.md) recovers a known charged scalar solution for a simple pole. A separate argument excludes all higher integer pole orders within the chosen static family. Lean checks polynomial identities for the solutions and the final algebraic obstruction. The tensor reduction, real-domain analysis and completeness of the search are outside those proofs.

## Classical fields and weak gravitational sources

~~~sh
uv run --locked python -m physics_cas field examples/field/wave.toml
uv run --locked python -m physics_cas field examples/field/matter.toml --json build/matter.json
scripts/field --replay
# After scripts/setup
uv run --locked python -m physics_cas field --replay build/matter.json --case 2 --verify
~~~

The [field laboratory](field.md) handles polynomial first-order densities with up to four independent coordinates. It derives Euler equations, fits action coefficients using specified local gauge transformations and searches for conserved currents modulo identically vanishing divergences. Use `degree` to enumerate monomials, or supply `[[current]]` columns. For a tensor each row holds one vector current. The same column weight applies to every row.

The [spin-two source study](../research/006-source.md) recovers the linearized Einstein operator up to normalization. A separate search in a nine-tensor library yields a single conserved source up to scale when both interactions are present. The electromagnetic, charged and neutral sectors then have equal weights. Turning off both interactions gives three independent weights. This classical calculation omits gravitational backreaction. Lean checks local differential identities and the implications of selected coefficient equations. Model compilation and extraction of those equations are checked separately in SymPy.

## Synthesis and experimental design

~~~sh
uv run --locked python -m physics_cas synth examples/synth/orbit.toml
uv run --locked python -m physics_cas synth examples/synth/free_fall.toml
scripts/synthesis --replay
~~~

The [synthesis engine](synthesis.md) generates finite libraries of vector laws, fits exact or interval observations, and enumerates inclusion-minimal compatible sets of terms. It also computes bounds in the full family and designs follow-up measurements. A unique fitted flow can be exported to lab. After scripts/setup, run `scripts/synthesis --verify` to check the generated Lean proofs.

The [free-fall study](../research/004-free-fall.md) compares 45 hypothetical material pairs in a two-coefficient model using published MICROSCOPE and Eöt-Wash results. The two adopted error bands permit zero signal. Their widths are analysis choices with no assigned joint confidence level. Lean checks sharp bounds from the compiled inequalities. The physical model, measurements and ranking are external to those proofs.

## Model laboratory

The [lab guide in Russian](lab.md) covers autonomous flows, geodesic equations for a supplied metric, and [static force models](../research/003-geometry.md). From the repository root, run

~~~sh
uv run --locked python -m physics_cas lab examples/lab/restore_rotation.toml
uv run --locked python -m physics_cas lab examples/lab/point_lift.toml --json build/point.json
scripts/lab --replay
# After scripts/setup
uv run --locked python -m physics_cas lab --replay build/point.json --verify
~~~

Use [flow](../examples/lab/quadratic_flow.toml) for arbitrary first-order equations, [metric](../examples/lab/hyperbolic.toml) for a symmetric matrix in a regular chart, or [lift](../examples/lab/point_lift.toml) for static potentials. A degree bound generates monomials and `extra` adds specified functions. Use `conserve` or `vacuum` with `solve` to fit parameters by affine identities. The system rebuilds the model after substitution. Lab uses normalized coordinates without dimension checks.

Reports store symbolic results, input and the SymPy version. Replay compares a fresh calculation with the entire report. It also succeeds for a reproducible [failed vacuum condition](../reports/lab/magnetic_obstruction.json). Lean checks conservation along solutions of the final ODE. Geometry, fitting and functional rank remain symbolic.

## Inverse actions and parameter families

~~~sh
uv run --locked python -m physics_cas lab examples/action/magnetic.toml
uv run --locked python -m physics_cas lab examples/action/monopole.toml
scripts/action --replay
# After scripts/setup
uv run --locked python -m physics_cas lab examples/action/monopole.toml --branch 1 --verify
~~~

Use `kind = "lagrangian"` with a scalar `lagrangian` and coordinates only, or append an `[action]` table to an existing second-order system. For a flow, list coordinates first and velocities second. The [inverse search](action.md) removes terms with identically zero Euler operator, selects a locally regular representative and computes time-independent point symmetries up to a total derivative. It checks the charges and fits their affine Poisson brackets. Other regular representatives may have different symmetries.

The separate `vary` option looks for increases in the dimension of the space of first integrals. In the [MICZ–Kepler benchmark](../research/005-monopole.md) the force family and 97 trial functions are given. The search recovers the known tuning $h=g^2$, with seven linearly independent integrals and differential rank five. Lean checks conservation for the selected equations and, when an action is available, differential identities for the Lagrangian and momenta. Rank, parameter classification, gauge comparison and physical identification are symbolic checks.

## Try the Kepler problem

Install [uv](https://docs.astral.sh/uv/) and run

~~~sh
git clone https://github.com/legostin/physics-cas.git
cd physics-cas
uv run --locked python -m physics_cas examples/kepler.toml
~~~

The [input file](../examples/kepler.toml) contains the entire search specification.

~~~toml
inverse_radius = true
force = ["-g*x*rho^3", "-g*y*rho^3"]
degree = 3
~~~

Here $\rho=1/\sqrt{x^2+y^2}$ and $r>0$. The program tests 55 nonconstant monomials in $x,y,v_x,v_y,\rho$. It recovers energy, angular momentum and the two components of the Laplace–Runge–Lenz vector up to constant factors. Three are functionally independent at generic states. The output names them I1 through I4. The physical interpretation comes after the search.

Install [elan](https://lean-lang.org/install/) for formal checking. The first setup needs Git, network access and several gigabytes of disk space.

~~~sh
scripts/setup
uv run --locked python -m physics_cas examples/kepler.toml \
  --verify --emit build/Kepler.lean
scripts/lake env lean examples/Kepler.lean
~~~

Compare the generated file with the [published theorem](../examples/Kepler.lean). The inverse-radius derivative follows from differentiating the geometric constraint on an open interval. The proof uses [dimensioned signals](../PhysicsCAS.lean) whose derivatives carry Mathlib proofs.

## Discover symmetries

~~~sh
uv run --locked python -m physics_cas examples/kepler.toml --poisson
scripts/symmetries
# After scripts/setup
scripts/symmetries --verify
~~~

The solver reconstructs the Hamiltonian from the discovered integrals and searches for linear and quadratic Poisson relations. Mechanical momenta include a magnetic contribution to their bracket. For Kepler motion, the [output](../reports/kepler-poisson.json) contains the three brackets, the Casimir identity and real forms by energy. Lean [checks the identities](../examples/KeplerPoisson.lean). Classification is symbolic. Compare the [resonant oscillator](../reports/resonance-poisson.json) with quadratic closure. See the [research log](../research/) and [catalogue of results](../solved/).

## Inverse problem for magnetic fields

The [research draft](../research/002-magnetic.md) proposes an argument for the planar magnetic rigidity conjecture. It needs independent review. The [inverse module](../physics_cas/magnetic.py) computes necessary differential conditions for two quadratic integrals. Run the calculation and compare its output with the published report.

~~~sh
uv run --locked python -m research.magnetic
diff -u reports/magnetic.json build/magnetic.json
uv run --locked python -m unittest tests.test_magnetic -v
~~~

Two implementations compare all coefficients of the relevant determinants. Lean [derives the determining equations](../PhysicsCAS/Magnetic/Transport.lean) and [proves a sufficient condition for constant fields](../PhysicsCAS/Magnetic/Rigidity.lean). The [short proof](../research/002b-local-rigidity.md) and [four-page PDF](../output/pdf/planar-magnetic-rigidity.pdf) include the remaining manual steps.

## Reproduce an experiment

~~~sh
uv run --locked python -m physics_cas examples/fields.toml \
  --vary magnetic --json build/fields.json
~~~

For a particle subject to Newtonian gravity, an electrostatic force and a uniform perpendicular magnetic field, the search recovers a conserved quantity proportional to

$$
J_z=m(xv_y-yv_x)+\frac{qB_z}{2}(x^2+y^2).
$$

At zero magnetic coupling the dimension of the kernel rises from two to four. The [general theorem](../examples/Fields.lean) and [zero-field theorem](../examples/Fields_case1.lean) cover both cases. This experiment assumes externally specified classical forces. It illustrates how to distinguish parameter regimes and observationally indistinguishable combinations of coefficients.

| Input | Coefficient to vary | Published result |
|---|---|---|
| [Combined forces](../examples/fields.toml) | magnetic | [Zero magnetic coupling](../reports/fields.json) |
| [Combined forces](../examples/fields.toml) | electric | [Cancellation of radial forces](../reports/balance.json) |
| [Perturbed Kepler problem](../examples/orbit_family.toml) | b | [Recovery of the inverse-square case](../reports/orbit.json) |
| [Coupled oscillators](../examples/quartic_family.toml) | b | [Decoupling and the Garnier system](../reports/quartic.json) |
| [Equal linear stiffness](../examples/isotropic_family.toml) | b | [Three exceptional couplings](../reports/isotropic.json) |

Run the full set and the tests from the repository root.

~~~sh
scripts/research
uv run --locked python -m unittest discover -s tests -v
# After scripts/setup
scripts/research --verify
uv run --locked python -m unittest tests.lean_checks -v
~~~

The fast run writes to build/research. The verified run regenerates the five checked reports in reports. The CLI currently prints Russian messages. The JSON keys, equations and status names are language-independent.

## Method and limitations

The [search](../physics_cas/discover.py) builds a sparse matrix of Lie derivatives and computes its exact nullspace modulo constants. Polynomial first-integral search by undetermined coefficients is an established method, also discussed in [Sogokon et al., Pegasus](https://www.cs.cmu.edu/~smitsch/pdf/pegasus-fmsd.pdf#page=16). For inverse-radius models the program reduces polynomials modulo $\rho^2(x^2+y^2)-1$.

The [family analysis](../physics_cas/family.py) factors a nonzero maximal minor to identify candidate rank drops, then recomputes the full kernel at each supported root. One coefficient varies while others remain generic. Factors outside the supported linear class produce UNRESOLVED. The method can miss changes that preserve the kernel dimension. NOT_FOUND applies only to the selected search space.

VERIFIED means Lean checked conservation of the entire reported basis for the generated equations and the axiom audit passed. The translation from the input, completeness of the search, functional ranks, exceptional parameter classification and physical interpretation remain outside that proof. See the [research notes in Russian](../RESEARCH.md) for derivations and benchmarks.
