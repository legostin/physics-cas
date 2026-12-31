# Monotone interpolation when every coordinate is uncertain

[Study 111](../111-isotone.md) · [Theorems in Lean](../../PhysicsCAS/Isotone.lean) · [Exact arithmetic](../../physics_cas/isotone_bounds.py) · [Independent rank enumeration](../isotone_reference.py)

## A pair test for boxes in arbitrary finite dimension

Consider a nonempty finite set of observations. For each row $i$ we may choose an input $x_i$ in the closed box $[l_i,h_i]\subset\mathbb R^d$ and an output in $[a_i,b_i]\subset\mathbb R$. All coordinates of all rows can be selected independently. The intervals are nonempty and may be singletons. For a coordinate in which the law should be nonincreasing replace $[l,h]$ by $[-h,-l]$ before applying this test.

**Theorem.** There is a single coordinatewise nondecreasing function $f:\mathbb R^d\to\mathbb R$ whose graph meets every box if and only if

$$
  \forall i,j,\qquad
  \left(\forall k,\ h_{ik}\le l_{jk}\right) \Longrightarrow a_i\le b_j.
  \tag{1}
$$

The necessity follows by evaluating $f$ at two chosen inputs. In particular, contact in every coordinate counts as a possible obstruction. At equal inputs a function must assign equal outputs.

### Sufficiency

Contract each input column to points, preserving (1) at every step. In the current column $k$ an ordered pair needs to be reversed if

$$
   i\succ j \quad\Longleftrightarrow\quad
   a_i>b_j\quad\text{and}\quad h_{im}\le l_{jm}\text{ for every }m\ne k.
$$

This relation is transitive. Indeed $a_i>b_j\ge a_j>b_p$ and each inequality in the other columns chains through $l_{jm}\le h_{jm}$. In the current column (1) implies $h_{ik}>l_{jk}$ on every such pair. We need $x_{ik}>x_{jk}$ simultaneously on the entire relation.

Take any positive $\delta$ at most the minimum of $(h_{ik}-l_{jk})/(a_i-a_j)$ over $i\succ j$. With no edges take $\delta=1$. Set

$$
 x_{ik}=\delta a_i+
 \max_{j=i\,\text{or}\, i\succ j}(l_{jk}-\delta a_j).
 \tag{2}
$$

The self term gives the lower bound. The choice of $\delta$ gives the upper bound for every other term. For $i\succ j$ the index set in the maximum for $i$ contains the entire set for $j$. Since $a_i>a_j$, (2) gives strict separation. Replacing that column by the chosen points therefore preserves (1). The Lean proofs are `IsotoneFit.chooseStrict` and `IsotoneFit.chooseBoxes`.

Once all inputs are fixed, define the function on all of $\mathbb R^d$ by

$$
 f(x)=\max\big(\{\min_j a_j\}\cup\{a_i:x_i\le x\}\big).
 \tag{3}
$$

The predecessor sets are nested along the order. At $x_j$ the self term gives $a_j$ and (1) bounds every term by $b_j$. This proves sufficiency. See `IsotoneFit.extension` and `IsotoneFit.boxes`.

One may also demand a continuous extension. For each pair with $a_i>b_j$ there is a strictly positive $D_{ij}=\sum_k\max(0,x_{ik}-x_{jk})$. Choose $L\ge0$ at least as large as every $(a_i-b_j)/D_{ij}$ for these pairs. Replacing each term of (3) by $a_i-L\sum_k\max(0,x_{ik}-x_k)$, and retaining the constant floor, gives a continuous nondecreasing map meeting the same boxes. No bound on $L$ is imposed. This paragraph is an analytic corollary outside Lean.

For fixed directions the decision costs $O(d n^2)$ comparisons for $n$ rows. The direct implementation of (2) checks up to $d-1$ other columns on each step and takes $O(d^2 n^2)$ operations. Unknown signs add $2^d$ choices to the decision. Minimising the number of rows in an explanation is an additional subset search, limited here to 14 rows. These counts ignore bit lengths.

## A sharp relative error threshold

For a positive point table $z$, allow independent changes of each entry to $[z(1-t),z(1+t)]$ with $0\le t<1$. Write $s_i$ for the output. Fix directions, and take a pair $i,j$ whose inputs are in the requested order but $s_i>s_j$. For the inputs use the original positive values, reversing the comparison for a negative sign. Put

$$
 d_s=\frac{s_i-s_j}{s_i+s_j},\quad
 d_k=\frac{|z_{ik}-z_{jk}|}{z_{ik}+z_{jk}},\quad
 r_{ij}=\min(d_s,d_1,\ldots,d_d).
$$

This pair is forced to violate the law exactly while $t<d_s$ and $t\le d_k$ for every input. Hence the forbidden interval ends **closed** when $r_{ij}<d_s$ and **open** otherwise. A pair already incomparable or compatible at zero cannot become a forced contradiction upon enlargement. For one sign vector the infimum of feasible errors is the maximum $r_{ij}$ among its violations, or zero for none. The endpoint is feasible unless some maximiser forbids it. Take the minimum over sign vectors, preferring an attainable minimum in a tie. By (1) there are no further collective obstructions. A repeated input with different outputs illustrates a zero infimum that cannot be attained.

If only outputs can move, take $d_s$ alone. The optimum is always attained. This is weighted $L_\infty$ isotonic regression with weights $1/s_i$. The fixed-input formula is known, see [Stout, page 2](https://arxiv.org/pdf/1507.02226#page=2). The Lean results `IsotoneFit.ratio` and `IsotoneFit.output` prove the decision at a given error.

## Uncertain point values and the order of quantifiers

In study 111 the true values themselves lie in small positive intervals $[L,H]$. For a proposed error $t$ the union of all corrected intervals for an entry is $[L(1-t),H(1+t)]$. The intersection is $[H(1-t),L(1+t)]$ if nonempty. The first permits the most favourable true table. A single corrected table inside the second works for every true table.

For one orientation the largest possible cost over true tables is obtained by maximising the obstruction of each ordered pair separately. For a positive input sign choose $L_i,H_j$, for a negative sign $H_i,L_j$, and for the output $H_i,L_j$. Different pairs can require different true tables. The maximum over pairs commutes with the worst choice of table. A common corrected table requires the additional lower bound $\max (H-L)/(H+L)$ for all intersections to be nonempty. The [report](../../reports/isotone/demo.json) distinguishes these quantities.

For a choice among signs, use

$$
 \min_{\sigma}\inf_z r_\sigma(z)
 \ \le\ \min_{\sigma} r_\sigma(z_*)
 \ \le\ \min_{\sigma}\sup_z r_\sigma(z).
$$

Here $z_*$ is any actual table inside the enclosures and $r_\sigma$ is the infimum at sign vector $\sigma$. The upper bound can be conservative when the best signs depend on $z_*$. Correlations between true physical values can make either bound conservative. The changes allowed by the error model are independent. Common calibration errors or changes required to solve a field equation need separate models.

## Checks and prior work

The [Lean certificate generator](../../physics_cas/isotone_lean.py) proves impossibility at an explicit safe error for excluded two-input tables. It checks the fitted signed inputs, output values, interpolation and common error bounds. If a threshold is unattained the example uses a slightly higher error for a feasible witness. If exclusion ends strictly before the threshold its certificate uses a slightly lower error. The general equivalence (1) is a Lean theorem for arbitrary finite dimension. Enumeration of signs, threshold optimisation, translation of the model and evaluation of the field enclosures are external.

The [independent check](../isotone_reference.py) enumerates total orders refining the input coordinates, pruning by lower bounds. In each order, prefix maxima of lower endpoints must not exceed suffix minima of upper endpoints. Interpolation between these two monotone lists using strictly increasing interior weights leaves exactly the forced ties. At the infimum all newly comparable pairs are tested again. This approach agrees with (1) on [3,990 seeded tables](../../reports/isotone/controls.json), checking both the infimum and its attainment for union and intersection.

[Tupelly, Kreinovich and Villaverde](https://www.cs.utep.edu/vladik/2004/tr04-19a.pdf) studied consistency of a single-valued monotone function when both the scalar input and output have interval uncertainty. [Platon et al., definitions 1–3](https://www.cs.utep.edu/vladik/2004/tr04-27b.pdf#page=3) allow vertical segments for one input. Here the input is a vector and the output is single-valued even at a contact. We make no priority claim for the multidimensional statement, construction or application.
