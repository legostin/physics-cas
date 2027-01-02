# First derivatives, mixed derivatives and the degree gap for planar products

[Interactive diagram](../../examples/prolong/modes.html) · [General search](../../docs/prolong.md) · [Finite survey](../../reports/prolong/grid.json) · [Point theorem](../../PhysicsCAS/CrossJets.lean) · [Field theorem](../../PhysicsCAS/CrossSpin.lean) · [Independent scalar study](independent-scalars.md)

## Model and results

Consider commuting classical coefficients in characteristic zero. In the binary form convention a free chiral field of degree $r$ has helicity magnitude $r/2$. Here we **impose plane symmetry on both factors** and study the resulting coefficient system directly. For degree two the [Maxwell dictionary](../../PhysicsCAS/CrossCartesian.lean) checks the identification. The [spin-two target study](crossing-waves.md) removes this symmetry assumption on the Maxwell factors. The arbitrary-degree theorems here use the explicit planar coefficient equations as their starting point. There is no quantization or particle selection rule in these statements.

With $z=Y/X$ recording the coefficient index, write

$$
A(z)=\sum_{j=0}^r A_j z^j,\qquad B(z)=\sum_{j=0}^s B_j z^j,\qquad 0<r\le s.
$$

Only the first coefficient of each factor can depend on $u$ and only the last can depend on $v$. All interior coefficients are constant. Require the same pattern in the output $W$ of degree $r+s$, with both extreme derivatives nonzero. We distinguish two questions.

* **At one event**, take $W=AB$ with unit scalar. Impose the required first derivatives of $W$ at that event. Ask for which individual indices $j$ there exists an example with $W_j\ne0$. Then impose the mixed derivative $W_{uv}=0$ at that event as well.
* **As a field identity**, allow $SW=AB$ for any nonzero scalar. Determine all $W$ admitting such a product in the differential field.

The first question has an arithmetic answer. Let $h=s-r$.

| Degrees | Possible nonzero indices using first derivatives | Also impose the mixed derivative |
| --- | --- | --- |
| $h=0$ | $0,r,2r$ | $0,2r$ |
| $h>0$ and $h$ divides $r$ | $h,2h,\dots,2r$ | Incompatible assumptions |
| $h>0$ and $h$ does not divide $r$ | $h,r,s,2r$ | Incompatible assumptions |

This table gives the union of attainable indices. Values at distinct indices need not be freely specifiable. For degrees 6 and 8 the first test allows $2,4,6,8,10,12$. At 5 and 8 it allows $3,5,8,10$. The second test excludes both products.

The field identity exists precisely when $r=s$, every interior coefficient of $W$ vanishes and for some nonzero constant $\tau$ and some $a,c$ in the field,

$$
W_0=\tau a^2,\qquad W_{2r}=-\tau c^2.
$$

In every realization the scalar is constant and the individual factors have no interior coefficients. A realization with $S=1$ always exists when the conditions hold. The root conditions cannot simply be dropped over a prescribed differential field.

For background, [Brown and Spence](https://arxiv.org/abs/2508.00711) develop higher-spin field-strength multicopies with sums of powers of Maxwell fields and study Kerr–Schild examples. Our problem fixes a two-factor product and two independently varying extreme modes. Scientific priority for the statements here has not been established.

## Proof of the point theorem

Put $p=A_{0,u}$, $q=B_{0,u}$, $v_1=A_{r,v}$, $w=B_{s,v}$. For some $U,V\ne0$ the first derivative conditions are exactly

$$
p B+q A=U,\qquad v_1 B+w z^h A=V z^s .
$$

The second identity has been divided by $z^r$. The additional mixed test is the vanishing of $p w z^s+q v_1 z^r$. These are identities in the auxiliary variable only. First derivatives and values are independent data at a single event. Every assignment can be realized by giving the extreme coefficient profiles affine dependence with the prescribed slopes at the event.

### Equal degrees

When $h=0$ the two row vectors $(p,q)$ and $(v_1,w)$ are independent, since otherwise their outputs $U$ and $Vz^s$ would be dependent. Both $A,B$ therefore have support in $\{0,r\}$. The product has support in $\{0,r,2r\}$. If the mixed test holds, $pw+qv_1=0$ together with the nonzero determinant implies $pv_1\ne0$. Multiplying the middle coefficient by $p v_1$ gives

$$
p v_1(A_0B_r+A_rB_0)=-(qv_1+pw)A_0A_r=0 .
$$

Both remaining extremes occur with $A=1+z^r$, $B=1-z^r$ and $(p,q,v_1,w)=(1,1,1,-1)$. The first-order witnesses below also work when $h=0$.

### Different degrees

If $p=0$ then $A$ is a nonzero constant polynomial. Thus $v_1\ne0$ and $B$ has support in $\{h,s\}$. If $v_1=0$, the last equation forces $A$ to be a multiple of $z^r$ and $B$ has support in $\{0,r\}$. The product then has support in $\{r,2r\}$. The witnesses are

| $A$ | $B$ | $(p,q,v_1,w)$ |
| --- | --- | --- |
| $1$ | $z^h+z^s$ | $(0,1,1,-1)$ |
| $z^r$ | $1+z^r$ | $(1,-1,0,1)$ |

Suppose now $p v_1\ne0$. The constant term of the second and the highest term of the first equation imply $B_0=B_s=0$. Thus $q,w,A_0,A_r$ are all nonzero. Whenever $A_i\ne0$ and $i>0$, the first equation forces $B_i\ne0$. Since $i\le r<s$, the second equation forces $i\ge h$ and $A_{i-h}\ne0$. Iteration gives $h\mid i$, in particular $h\mid r$. Every nonzero entry of $B$ is also supported on a positive such index. Consequently the product is supported at multiples of $h$ between $h$ and $2r$.

When $h\mid r$, take $A=\sum_{k=0}^{r/h} z^{kh}$ and $B=A-1$, with slopes $(1,-1,1,-1)$. The two first derivative equations hold with $U=V=-1$. Every listed multiple occurs with a positive integer coefficient, nonzero in characteristic zero. This also covers the two special supports above when $h>0$ divides $r$.

For $h>0$ the mixed test requires $pw=qv_1=0$. If $p=0$, then $q v_1\ne0$ as seen above. If $w=0$ then $v_1\ne0$, hence $q=0$, and $B$ would be simultaneously constant and a nonzero multiple of $z^s$. This proves the contradiction.

The [point axioms](../../PhysicsCAS/CrossPoint.lean), [necessity](../../PhysicsCAS/CrossStride.lean), [witnesses](../../PhysicsCAS/CrossAttain.lean) and [sharp result](../../PhysicsCAS/CrossJets.lean) formalize these steps without assuming propagation away from the event.

## Proof for a differential field

Now the equations hold as identities in the field, with $S$ allowed to vary. The products of extreme coefficients are $SW_0$ and $SW_{r+s}$. Both are nonzero, since the prescribed extreme derivatives are nonzero. The first product is constant in the $v$ and transverse directions, the last in the $u$ and transverse directions. The same is true of the corresponding $W$ coefficients. Hence $S$ is constant.

For $r<s$, differentiation in $u$ at index $s$ gives $pB_s=0$. Thus $p=0$, and index $r$ next gives $qA_r=0$. This contradicts $S W_{0,u}\ne0$. This shorter argument is valid here because the extreme coefficients are nonzero **as field elements**. In point data a nonzero derivative can occur at a zero of the profile.

For equal degrees the determinant argument kills the interiors of $A,B$. The surviving coefficients occupy indices $0,r$ in each factor. Replacing $X^r,Y^r$ by $X^2,Y^2$ reduces the remaining product equations to the planar Maxwell calculation. The [extreme-coefficient argument](crossing-waves.md#24-amplitudes-and-roots) proves both the middle cancellation and the common constant root condition. Conversely take $A=a+c z^r$ and $B=\tau(a-c z^r)$. Differentiating the two root relations shows these are valid planar factors. See [CrossSpin](../../PhysicsCAS/CrossSpin.lean).

## Reproduction and provenance

```sh
scripts/prolong --replay
scripts/prolong --verify
scripts/kernel PhysicsCAS.CrossJets Cross.Series.point_rule --threads 2
scripts/kernel PhysicsCAS.CrossSpin Cross.Series.degree_rule --threads 2
```

The [generic solver](../../physics_cas/prolong.py) receives the convolution, coordinate dependencies, two nonvanishing derivatives and a search order. It tries all coefficients and a constant, without an index formula. A sparse polynomial membership calculation returns identities with exact multipliers. The Maxwell experiment is retrospective. The degree survey suggested the extension, and extra first-order zeros on the expanded survey prompted the divisibility calculation. The formulas were then derived and formalized separately. The checked-in [survey runner](../prolong_checks.py) compares the recovered output with the formulas **after** solving. It is a regression test, with no prospective data claim.

For all 49 ordered degree pairs from 1 to 7, both orders were run. All 42 unequal pairs yield a certificate of contradiction at order two. The seven equal pairs yield all the interior zeros. The raw solver uses all derivative constraints through order two, whereas the general point theorem needs only the mixed one in addition to order one. The finite search does not itself prove the general theorem. The two independent export receipts are [point](../../reports/prolong/point.json) and [field](../../reports/prolong/spin.json). The [11 worked examples](../../examples/workflow/prolong.toml) include the rotated test basis, the cubic inconsistency control and generated Lean implications. Those implications are over differential fields. The formal point classification uses separate finite-jet assumptions.
