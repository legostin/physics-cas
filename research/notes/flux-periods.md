# A period test for the two glide classes

[Study 108](../108-flux.md) · [Integer reduction](../../PhysicsCAS/FluxGraph.lean) · [Effective fluxes](../../PhysicsCAS/FluxClasses.lean) · [Local verification](flux-verification.md)

This note presents a conditional extension of the necessity test in [De Luca, Silverstein and Torroba, Exact.md, part 6](https://github.com/gbdl/ds-frontier/blob/17e778f1a80e3e3f0ec495c77283360f00e2feb4/section5/Exact.md). Part 6 establishes a constraint on the second pair of mixed coefficients. We use the same graph reduction to constrain all four at once and follow the remaining three-volume modulo half a unit. The argument about integral cycles below is a proposed mathematical extension for review. The Lean files cover the integer implications of the stated geometric inputs.

## Claim and hypotheses

Use the twist-four geometry and return maps of [the paper, equation (2.17)](https://arxiv.org/pdf/2612.30255#page=14), with the same wall ($j=1$), shifted prescription, product negative link characters, $c_0=-8$, $p'_3=20/3$. Use the period labels at zero continuous wall amplitudes in the flat frame. Write $(a,b,u',v',g)=(p_1,p_2,p'_1,p'_2,g)$. Primes on $u',v'$ distinguish coefficients from coordinates.

We take as inputs the following results of [the supplement](https://github.com/gbdl/ds-frontier/blob/17e778f1a80e3e3f0ec495c77283360f00e2feb4/section5/Exact.md).

1. Parts 1–5 give two simultaneous representatives, with four residues $0,0,0,0$ and $g=4\bmod 8$, or $4,4,4,4$ and $g=0\bmod 8$. The five steps by eight are independent at the stated $p'_3$.
2. Differences with the same boundary data are tested by integral three-cycles in the middle homotopy quotient. The pairings recover the period differences with factors $\pm16$. At fixed $p'_3$ the face coefficients vanish integrally and a representative is supported over the edge graph of the base. We use the full reduction, including the cone fibres and the coordinate holonomies.
3. The projected constant three-form $\Omega=du\wedge dv\wedge ds$ is the test for $g$. It is invariant under both returns. Orientations throughout may change the overall signs of periods.

**With those inputs, the two classes exhaust the five real period labels.** Equivalently,

$$
a\equiv b\equiv u'\equiv v'\equiv 0\ \text{or}\ 4\pmod8,\qquad
g+a\equiv4\pmod8 .
$$

The same residue must be chosen for all four entries. This classifies the image in the period coordinates only. It leaves possible torsion choices, equivalences under diffeomorphisms and the full spectra of distinct lifts open. The additional minimum in study 108 uses only input 1.

## 1. Edges and cone fibres

In the order $u,v,t,s$ write $\Lambda'=\mathbb Z^4+\mathbb Z d'$ with $d'=(1,1,1,1)/2$. The ordinary middle fibre is $F=\mathbb R^4/\Lambda'$. Let $C$ be the order-two cone return. The fibre over the cone vertex is the homotopy quotient $F_{hC_2}$, with an ordinary fibre mapping into it. As in part 6, centre the coordinates at a fixed point and use the lattice basis $d',C_*d',e_u,e_t$. In that basis the cone action permutes the first two factors, inverts one circle and preserves the other. The product cellular complex with one vertex and edge per circle has zero boundary. After crossing with a free resolution and dividing by the group, the total differential therefore preserves the fibre degree.

We need two consequences. The kernel in degree two of the map from the ordinary fibre consists of $(C_*-1)P$. In degree three the quotient by the image of the ordinary fibre is torsion. Indeed, in total degree three the part in group degree zero consists of fibre coinvariants. Each positive group degree contributes only torsion since the group is finite. The splitting by fibre degree matters here. A filtration alone could leave an integral index in the free part. Thus every real $\Omega$ period from a cone vertex is already a period from the ordinary fibre.

For precision, enlarge the graph by a loop at each cone vertex. Use ordinary fibres on this enlarged graph, with return $C$ on the new loop. Its mapping torus maps to the cone fibre by using a path in the contractible free group space from one lift of the vertex to its translate. Choose edge trivialisations consistently at the two ends. A cone imbalance can now be cancelled by a coefficient on this loop.

To see what is preserved, take the pair consisting of the total space over the graph and the union of its vertex fibres. By [excision and the exact sequence of a pair](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf#page=128), relative $H_3$ is a direct sum of edge copies of $H_2(F)$. Its boundary is the sum of the transported endpoint classes. The extra loops make this sum zero in the ordinary vertex fibres. Exactness then lifts those edge data to an **integral** three-cycle over the enlarged graph. Under the map back to the original space the extra loops lie at vertices. The difference from the given cycle has zero relative class and hence comes from vertex fibres. This justifies keeping $\Omega$ modulo ordinary fibre periods. The mixed tests vanish on vertex fibres.

## 2. Simultaneous parity

Trivialise along a spanning tree. Rewrite the remaining paths as words in the two glides $A,B$ and their inverses as in part 6. Unit base translations are squares, and a backwards edge contributes the negative of its transported coefficient to a forwards edge. There are total bivectors $P,Q\in\bigwedge^2\Lambda'$ on the two generators. With linear parts $A_*=(-,+,-,-)$ and $B_*=(+,-,-,-)$ the boundary equation gives

$$
P_{uv}=-Q_{uv},\qquad P_{vt}=P_{vs}=Q_{ut}=Q_{us}=0 .
$$

The mixed periods are, up to signs, $8P_{ut},8Q_{vt},8P_{us},8Q_{vs}$ in the order $a,b,u',v'$. This follows by integrating each test form in part 1 over a transported two-cycle and half a unit of the corresponding base direction. The connection part of the third one-form contains a second base differential and drops out.

For any such bivector $P$ one has $2P_{ij}\equiv r_i-r_j\bmod 2$ for a vector $r\in\mathbb Z^4$, by expanding $P_{\mathbb Z}+r\wedge d'$. Thus $P_{vt}=P_{vs}=0$ implies $2P_{ut}\equiv 2P_{us}\equiv 2P_{uv}$ and $2P_{ts}\equiv0$ modulo two. The other glide gives the corresponding result with $u,v$ exchanged. The $uv$ equation joins the two parities. All four differences are therefore multiples of four and agree modulo eight. In particular their signs are immaterial. Compare first with the representative with zero mixed periods.

By input 1 we can now subtract a second known representative with the **same four actual coefficients** and $g_*=4-a$. In this comparison every mixed period vanishes. Applying the edge calculation to that difference leaves

$$
P=k\,e_u\wedge e_v+r\,e_t\wedge e_s,\qquad
Q=-k\,e_u\wedge e_v+l\,e_t\wedge e_s,\qquad k,r,l\in\mathbb Z .
$$

The integrality of $k$ follows from the now vanishing mixed minors. The same parity calculation gives integral $r,l$. These implications are `FluxGraph.parity`, `mixed` and `residual` in Lean, using doubled minors.

## 3. The residual volume

Project away $t$. The fibre becomes

$$
T=\mathbb R^3/(\mathbb Z^3+\mathbb Z(1,1,1)/2)
$$

with coordinates $u,v,s$. Its fundamental volume for $\Omega$ is $1/2$. Consequently the projection of each ordinary vertical integral three-cycle has volume in $\tfrac12\mathbb Z$. The cone calculation above gives the same conclusion at the special vertices.

There is a reason to carry out this projection **before** replacing paths by words for the volume test. The $t$ return can depend on the base point. The projected fibre has constant affine transition functions. The two inverse glides act there by

$$
A:(u,v,s)\mapsto(-u,v,\tfrac12-s),\qquad
B:(u,v,s)\mapsto(u,-v,-s).
$$

Translations by elements of the projected lattice already act trivially. Use the bundle over a bouquet of two circles with those affine returns. The projected bundle over the enlarged graph maps to it. In the flat trivialisation collapse tree edges, and send each other edge along its word, with the fibre transported constantly between successive letters. The end transition equals the actual projected return, including the affine shift. This gives a well-defined piecewise map preserving the vertical form. Equivalently, the projected bundle is the pullback along this graph map. It sends the edge data to the projections of $P,Q$ by the same transport rule. Contributions of the added tree paths cancel by vertex balance. The $ts$ terms project to zero in $H_2(T)$.

Let $U$ be the integral coordinate torus at $s=0$. Its lattice in that plane is exactly $\mathbb Z^2$. The two projected edge coefficients are $k[U],-k[U]$. Both affine returns send $U$ to **the same set** $U$ with reversed orientation. For $A$ this uses the equivalence of the planes $s=1/2$ and $s=0$ in $T$. The action includes a translation in $u,v$ on that torus.

A representative on the bouquet is obtained by sweeping $kU$ and $-kU$ at constant coordinates along the two edges. The boundary classes cancel in $H_2(U;\mathbb Z)$, so the residual boundary bounds an integral three-chain in $U$. Both sweeps and that chain integrate to zero against $\Omega$. The exact sequence for the bouquet and its single vertex fibre shows that any other integral representative with these two coefficients differs, in homology, by a vertical cycle. Its additional volume belongs to $\tfrac12\mathbb Z$. Pulling this statement back to the original comparison, including the discarded vertex periods, yields

$$
g-g_*=\pm16\int\Omega\in8\mathbb Z .
$$

This proves the claimed residue under the geometric hypotheses. In particular it does not discard the nontrivial closing volume in part 4 of the source. That volume arises for nonzero **mixed** coefficients. The zero-volume representative above is used only after subtracting an already available lift of all four of them.

## 4. Scope of the checks

[FluxGraph.classification](../../PhysicsCAS/FluxGraph.lean) takes construction, mixed edge data and the vertical period implication as hypotheses. [FluxClasses.lean](../../PhysicsCAS/FluxClasses.lean) then determines the effective integer image and every inverse for the explicit two-class set, independently of the geometric argument. The [control run](../../reports/flux/controls.json) also enumerates 33,614 raw tuples. That finite sample is a regression check only.
