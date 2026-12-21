# 002 · Quadratic superintegrability in a planar magnetic field

See the [short local proof](002b-local-rigidity.md) for a second argument avoiding the jet determinant.

**Research draft for independent review.** The argument below proposes a proof of a classical rigidity conjecture. Its computational parts can be reproduced locally. Lean derives the determining equations and a conditional rigidity theorem from the flow. The full argument has neither been formalized nor independently refereed. Priority is unknown.

[Data](../reports/magnetic.json) · [Inverse solver](../physics_cas/magnetic.py) · [Calculations](magnetic.py) · [Integer cross-check](integer_jets.py) · [Lean](../examples/MagneticRigidity.lean) · [Tests](../tests/test_magnetic.py)

## Question and scope

Ekelchik and Marchesiello, [*Superintegrable 2D systems in magnetic fields with a parabolic type integral*](https://arxiv.org/abs/2604.20465), pose the question on [p. 59](https://arxiv.org/pdf/2604.20465#page=3) and review the outstanding cases on [p. 76](https://arxiv.org/pdf/2604.20465#page=20). See also Bérubé and Winternitz, [*Integrable and superintegrable quantum systems in a magnetic field*](https://arxiv.org/abs/math-ph/0311051), for earlier work including Cartesian and polar symbols. We give the reductions here so their use can be checked directly.

**Proposed statement.** On a connected open subset of the Euclidean plane, take real smooth time-independent fields $B,W$, with $B$ not identically zero. Use unit mass, mechanical momenta $P,Q$, and

$$
H=(P^2+Q^2)/2+W(x,y),\qquad
\{x,P\}=\{y,Q\}=1,\qquad \{P,Q\}=-B(x,y)
$$

with other elementary brackets zero up to antisymmetry. Suppose $H$ and two further smooth autonomous first integrals are functionally independent on an open set. Both further integrals are polynomials of degree at most two in $P,Q$ with smooth position-dependent coefficients. Their brackets with $H$ vanish identically in the momenta, across all energies. Then $B$ and $W$ are constant. Conversely these constants with $B\ne0$ give such a system.

The sign agrees with $P=p_x+A_1,\ Q=p_y+A_2$ in the source. In the main CAS convention the force coefficient is $\beta=-B$. This draft makes no assertion about a single energy, quantum operators, complex fields, non-Euclidean metrics, higher degrees or time-dependent integrals. A varying field with just one extra integral is compatible with the statement. The result would constrain models in classical mechanics. It gives no identification of fundamental interactions.

## 1. A test using the coefficients linear in momentum

Write an integral as

$$
I=K+k_1P+k_2Q+m,\qquad K=A P^2+T P Q+C Q^2,\qquad S=A-C.
$$

The flow is $\dot x=P,\ \dot y=Q,\ \dot P=-W_x-BQ,\ \dot Q=-W_y+BP$. In descending degree, $\dot I=0$ gives

$$
P K_x+ Q K_y=0,
$$

$$
k_{1x}=-TB,\qquad k_{2y}=TB,\qquad k_{1y}+k_{2x}=2SB, \tag{1}
$$

$$
m_x=2A W_x+T W_y-B k_2,\qquad
m_y=T W_x+2C W_y+B k_1,\qquad k\cdot\nabla W=0. \tag{2}
$$

The analogous linear vector for the second integral will be denoted by $s$. Define $D=k_1s_2-k_2s_1$. Where $D\ne0$, equation (2) for both integrals gives $\nabla W=0$ on a neighbourhood. Commuting the derivatives of $m$ there gives $\operatorname{div}(Bk)=0$. By (1), $\operatorname{div}k=0$, hence $k\cdot\nabla B=0$. The same holds for $s$, giving $\nabla B=0$ there too.

Consequently on any open patch where either gradient is nonzero throughout, **$D$ must vanish identically**. We can always restrict a putative patch of variation to a smaller rectangle, or a sector avoiding coordinate singularities. We will rule out such a patch. For a fixed $B,K$ every solution of (1) differs from any particular one by

$$
(fy+g,-fx+j).
$$

Indeed the homogeneous system gives one function of $y$ and one of $x$ with opposite constant derivatives. We allow an independent $(ny+o,-nx+p)$ for $s$ throughout. These six constants matter in the uniform-field cases.

Eliminating $k$ by differentiating (1) yields the necessary equation

$$
\mathcal C_K(B)=(\partial_{xx}-\partial_{yy})(TB)-2\partial_{xy}(SB)=0. \tag{3}
$$

This is the linear part of the inverse problem. A finite search for $B$ in a trial span can suggest candidates. The arguments below use (3) for arbitrary smooth $B$.

## 2. Why the following pairs suffice

Integrating the cubic equations gives $A=A(y)$, $C=C(x)$, $T_x=-A_y$, $T_y=-C_x$, hence $A''=C''$ is constant. With $L=xQ-yP$, all symbols lie in the real span of

$$
P^2,\ PQ,\ Q^2,\ LP,\ LQ,\ L^2.
$$

Work modulo the leading term of $H$. Adding a constant multiple of $H$ changes neither (1) nor $k$.

We can arrange two independent quadratic symbols modulo that term. If the initial symbols are dependent, a constant linear combination gives a nonconstant first-order integral $F$ after subtracting a multiple of $H$. An integral depending only on position would be constant. Its first-order symbol is a nonzero Euclidean Killing vector by the homogeneous version of (1). Use $F^2$ for one quadratic symbol. If the remaining symbol is dependent on this square modulo the energy, subtract the square and the energy to obtain a second first-order integral $G$ independent of $F$ modulo constants. The original functional independence rules out a constant relation. In this case use $F^2,FG$. To see independence modulo the kinetic energy, an identity between the symbols has the form $F_1(\lambda F_1+\mu G_1)=\nu(P^2+Q^2)$. Evaluating perpendicular to the nonzero vector of $F_1$ forces $\nu=0$, then $\lambda=\mu=0$. These replacements need only preserve the existence of the two symbols.

Some linear combination cancels $L^2$. If the resulting symbol contains $L$ times a nonzero linear form, a rotation and rescaling make that term $LQ$. Translating the origin adds arbitrary multiples of $PQ,Q^2$ to $LQ$, enough to remove the constant quadratic part modulo energy. Subtract $LQ$ from the second as needed. This gives the pair

$$
K_1=LQ,\qquad K_2=a(P^2-Q^2)+bPQ+cL^2+dLP,\qquad (a,b,c,d)\ne0. \tag{4}
$$

Otherwise a Cartesian symbol is present. Rotate and rescale it to $P^2$ modulo energy. If the other has an $L^2$ term, normalize it to one and translate to remove both terms linear in $L$. Subtract the Cartesian symbol and energy to leave $L^2+bPQ$. If there is just a term linear in $L$, return to (4) by choosing it first. Two constant independent symbols reduce to $P^2,PQ$. This also covers a pair initially described as two elliptic integrals.

## 3. Differential elimination for the parabolic pair

Put $R=x^2+y^2$, $U=B_{xx}-B_{yy}$ and $V=B_{xy}$. Equation (3) for (4) reads

$$
-yU+2xV+4B_y=0, \tag{5}
$$

$$
(b+dx-2cxy)U+2(c(x^2-y^2)+dy-2a)V+4(d-2cy)B_x+8cxB_y=0. \tag{6}
$$

Subtracting $2cx$ times (5) from (6) leaves

$$
(b+dx)U+2(dy-2a-cR)V+4(d-2cy)B_x=0. \tag{7}
$$

Differentiate (5),(6) in all ways through three further derivatives. The resulting 20 homogeneous equations involve exactly the 20 derivatives of orders 1 through 5. Rows are ordered by total number of added derivatives, then increasing number of $y$ derivatives, then (5) before (6). Columns use increasing total order then increasing $y$ order. Denote the determinant by $J$. If $\nabla B\ne0$ somewhere, $J$ vanishes on a nonempty open set, so all its polynomial coefficients vanish. This argument needs no analyticity of $B$.

The [two implementations](../reports/magnetic.json) agree on all 786 nonzero terms of $J$ as a polynomial in $x,y,a,b,c,d$. The following entries suffice. The coefficients in the last column have been divided by $14\,155\,776$.

| Normalization | Monomial | Coefficient after division |
|---|---|---|
| $c=1$ | $x^{13}y^2$ | $d(2ad^2+b^2)$ |
| $c=1$ | $x^{12}y^3$ | $3bd^3$ |
| $c=1,d=0$ | $x^{12}y^2$ | $3b^3$ |
| $c=0,d=1$ | $x^7$ | $8a(4a^2+b^2)$ |
| $c=0,d=1$ | $x^6y$ | $12b(4a^2+b^2)$ |

We normalize a nonzero $c$ or, when $c=0$, a nonzero $d$ by dividing $K_2$ by that number. For $c=1$ the necessary alternatives are $b=d=0$ or $a=b=0,d\ne0$. For $c=0,d=1$ real coefficients force $a=b=0$. If a coefficient condition fails, $B$ is already constant and we go to section 5.

For two reductions use the 12 equations through two added derivatives. They act on 14 columns. Take in turn one of the first three columns $B_x,B_y,B_{xx}$ followed by all eleven columns from $B_{xy}$ onwards. The three resulting determinants form a row $M$ with $M\cdot(B_x,B_y,B_{xx})=0$ by multilinearity. This argument never divides by a minor. Direct computation gives

$$
\begin{aligned}
c=1,\ a=b=0:\quad &M=768d(y-d)^3 R^5 (y,-x,0),\\
c=d=0:\quad &M=-768b(4a^2+b^2)(bx-2ay)^3(0,1,0).
\end{aligned}
$$

The three unspecialized minors have 246, 267 and 0 nonzero terms respectively. Where a nonzero polynomial factor vanishes we extend the reduced equation by continuity from its dense complement.

## 4. All possible nonconstant fields for (4) from the necessary equations

Here and below $t,h,u,w,z$ are real constants local to each case. If a smooth field is nonconstant on a connected open set, we can work in a smaller open set with nonzero gradient. Coordinate axes and algebraic curves discarded in the calculations have empty interior.

**$c=1,b=d=0$.** Equation (7) gives $\partial_y((R+2a)B_x)=0$. Write $B_x=F(x)/(R+2a)$. Differentiate (5) in $x$ and substitute. After division by $-y/(R+2a)^3$, the result is

$$
(R+2a)^2 F''+(4R+24a)F=0.
$$

The coefficients of $y^4$ and then $y^2$ give $F''=F=0$. Equation (5) now gives $yB_{yy}+4B_y=0$, hence $B=t+h/y^3$. This includes $a=0$.

**$c=1,a=b=0,d\ne0$.** The first row of minors gives $yB_x-xB_y=0$, so locally $B=F(R)$. Equation (5) reduces to $4y(RF''+2F')=0$, hence $B=t+h/R$.

**$c=0,d=1,a=b=0$.** Multiplying (5),(6) by $-y,x$ and adding yields $(RB)_{xx}-(RB)_{yy}=0$. Using $x,y$ instead gives $(RB)_{xy}=0$. Thus $RB=tR+h+ux+zy$. A rotation followed by the corresponding change of basis in the span of $LQ,LP$ sets $z=0$.

**$c=d=0,b\ne0$.** The second row of minors gives $B_y=0$. Equation (5) then gives $B_{xx}=0$, hence $B=t+ux$.

**$c=d=b=0,a\ne0$.** Take $K_2=P^2$ modulo energy and rescaling. Now $B_{xy}=0$, so $B=F(x)+G(y)$ locally. Equation (5) gives $F''=G''+4G'/y$, a constant. Integration yields $B=t+ux+w(5x^2+y^2)+h/y^3$.

## 5. Why the candidates in sections 3–4 fail the lower-order equations

For reproducibility the following particular solutions of (1) specify every term used to test $D=0$. Each pair $(k,s)$ below always includes the arbitrary homogeneous additions in section 1. The [calculation](magnetic.py) substitutes each vector into (1) before computing $D$.

**Uniform part.** For $B=1$ particular vectors for $LQ,LP,L^2,PQ,P^2$ respectively are

$$
\begin{aligned}
K_0&=(xy,-(y^2+3x^2)/2),&
S_0&=(-(x^2+3y^2)/2,xy),\\
T_0&=R(y,-x),&
M_0&=(-x,y),\qquad C_0=(0,2x).
\end{aligned}
$$

For (4) include $tK_0$ and $t(cT_0+dS_0+bM_0+2aC_0)$. For a purely uniform $B=t\ne0$, the $y^5$ coefficient of $D$ is $ct^2/2$. With $c=0$, the $x^4$ coefficient is $-3dt^2/4$. With $c=d=0$, the coefficients of $x^3,y^3,x^2y$ are $-3bt^2/2,nt/2,t(8at+n)/2$. Vanishing would give $b=n=a=0$, contradicting (4). Thus $W$ is constant in the uniform case.

For variable fields keep those uniform terms and add the following vectors, each multiplied by its field coefficient.

**Inverse cube, $c=1,b=d=0$.** For $1/y^3$ add

$$
k=(x/y^2,1/y),\qquad s=((x^2-2a)/y^2,2x/y).
$$

The coefficient of $y^{-3}$ in $D$ is $h^2(x^2+2a)$, forcing $h=0$.

**Radial inverse square, $c=1,a=b=0,d\ne0$.** Write $\ell=\log r$, $r=\sqrt R$ and choose a local angle $\theta$ with derivatives $(-y/R,x/R)$. For $1/R$ add

$$
k=(-\theta,-\ell),\qquad s=2\ell(y,-x)+d(-\ell,\theta).
$$

The coefficient of $\ell^2$ in $D$ is $h^2(2y-d)$. This forces $h=0$. To justify coefficient comparison in this and the next case, restrict to each ray in a sector. The functions $r^j(\log r)^i$ for finitely many distinct pairs of nonnegative integers are linearly independent on an interval of positive radii. Indeed, set $r=e^v$ and apply a product of operators $(\partial_v-j)^N$ to kill all exponents but one, with $N$ larger than the polynomial degrees. On the remaining exponent these operators induce invertible maps on polynomials of bounded degree. This argument needs no global branch of the angle.

**Two parabolic symbols.** The additional vectors for $1/R$ and $x/R$ are, respectively,

$$
\begin{aligned}
k_h&=(-\theta,-\ell),&s_h&=(-\ell,\theta),\\
k_u&=(y(\ell-1),-x\ell),& s_u&=(-x-y\theta,x\theta).
\end{aligned}
$$

The coefficient of $\ell^2$ is $-h(h+ux)$, forcing $h=0$. Then the coefficient of $\ell$ is $u(x s_1+y s_2)$, in which the angle cancels. Its homogeneous part of degree two is $-u^2x^2$. Indeed the homogeneous rotational addition to $s$ has zero scalar product with $(x,y)$, translations give degree one and the uniform field gives degree three. Thus $u=0$.

**Parabolic and Cartesian.** For $ux$ in the field add $u$ times

$$
k_u=(x^2y/2+y^3/6,-xy^2/2-5x^3/6),\quad
s_u=b(-R/2,xy)+(0,2ax^2).
$$

When only $t+ux$ is present, the $x^5$ coefficient is $-5bu^2/12$. If $b=0$, the $x^4y$ coefficient is $au^2$. One of these conditions forces $u=0$ for every nontrivial Cartesian symbol.

In the aligned case with $K_2=P^2$ take $a=1/2,b=0$. Include the terms for $h/y^3$ and $w(5x^2+y^2)$,

$$
\begin{aligned}
k_h&=(x/y^2,1/y),& s_h&=(-1/y^2,0),\\
k_w&=(5x^3y/3+xy^3,-5x^2y^2/2-y^4/4-35x^4/12),&
s_w&=(2y^3/3,10x^3/3).
\end{aligned}
$$

The $y^{-3}$ coefficient is $h^2$ and the $x^6y$ coefficient is $50w^2/9$. Both must vanish. This reduces to the linear field just treated.

## 6. The remaining Cartesian pairs

In both cases $K_1=P^2$ gives $B=F(x)+G(y)$ on a rectangle. In the formulas below include the arbitrary homogeneous terms from section 1.

**$K_2=L^2+bPQ$.** Equation (3) gives

$$
(b-2xy)(F''-G'')-8yF'+8xG'=0.
$$

Take a mixed derivative. It gives $xF'''+5F''=yG'''+5G''$, a constant. Integration gives $B=t+wR+h/x^3+z/y^3+ux+vy$. Substitution into the preceding equation leaves $12b(h/x^5-z/y^5)-8uy+8vx=0$. Thus $u=v=0$, and $bh=bz=0$. Put

$$
C_R=(2y^3/3,2x^3/3),\qquad M_R=(-x^3/3-xy^2,x^2y+y^3/3).
$$

Use

$$
\begin{aligned}
k&=t C_0+w C_R+(-z/y^2,-h/x^2),\\
s&=(t+wR/2)T_0+b(t M_0+w M_R)
+(-2hy/x+zx^2/y^2,-hy^2/x^2+2zx/y).
\end{aligned}
$$

The $x^{-3}$ and $y^{-3}$ coefficients in $D$ are $-2h^2y$ and $-2z^2x$. Once these vanish, the $x^7y$ coefficient is $-w^2/3$. With $w=0$ the $x^3y$ coefficient is $-2t^2$. Thus $D=0$ on an open patch would require $B=0$ there.

**$K_2=PQ$.** Equation (3) gives $F''=G''$ constant. Rotate the linear part of $B$ to the $x$ axis and restore the two symbols by a constant change of basis modulo $H$. Now $B=t+ux+wR$. Use

$$
k=t C_0+w C_R+(0,ux^2),\qquad
s=t M_0+w M_R+u(-R/2,xy).
$$

The $x^6$ coefficient is $2w^2/9$. After setting $w=0$ the $x^4$ coefficient is $u^2/2$. For a constant field the coefficients of $x^2,y^2$ are $t(2t-f),ft$. Their sum forces $t=0$.

## 7. Conclusion and checks

If $\nabla B$ were nonzero anywhere, sections 3–6 would rule out the required identity $D=0$ on a smaller patch. Hence $B$ is constant on the connected domain. The hypothesis excludes the zero constant. The uniform calculations similarly exclude any patch with $\nabla W\ne0$. Conversely for constant $B\ne0$ and constant $W$, the functions $P+By$, $Q-Bx$ are first integrals. Their gradients together with that of $H$ have rank three for $(P,Q)\ne(0,0)$. This completes the proposed argument.

### Reproduction and ways to challenge the argument

~~~sh
uv run --locked python -m research.magnetic
diff -u reports/magnetic.json build/magnetic.json
uv run --locked python -m research.integer_jets
uv run --locked python -m unittest tests.test_magnetic -v
# After scripts/setup
scripts/lake env lean examples/MagneticRigidity.lean
~~~

* [The inverse solver](../physics_cas/magnetic.py) builds (3) from the leading symbol, searches the rational trial span and prolongs (3) with SymPy. The trial span is used for exploration only.
* [The second implementation](integer_jets.py) starts from the expanded equations (5),(6), applies the product rule with integers and forms the determinant by exterior products of rows. Both programs compare **every** coefficient of the four unspecialized determinants. In the integer implementation a packed exponent has six base-64 digits. Each entry has degree at most two in each variable, and a product uses at most 20 entries, so no carry occurs.
* [The branch calculations](magnetic.py) verify (1) for the proposed vectors with all six homogeneous constants and extract the displayed coefficients. The [tests](../tests/test_magnetic.py) check the convention against the original magnetic bracket. The data status is SYMBOLIC.
* [Transport](../PhysicsCAS/Magnetic/Transport.lean) defines a conserved quadratic observable by its directional derivative along the magnetic vector field at every phase point. Lean differentiates the observable and recovers all ten equations by cubic interpolation. [Compatibility](../PhysicsCAS/Magnetic/Compatibility.lean) derives (3) and the tangency condition using symmetry of mixed derivatives. [Rigidity](../PhysicsCAS/Magnetic/Rigidity.lean) proves that variation forces $D=0$ at the point, and that dense nonzero $D$ implies constant fields on a connected open domain. [Axiom checks and parameter split](../examples/MagneticRigidity.lean) include the $c=1$ split given its three coefficient equations. The reduction of symbols, jet determinants, integration of the remaining PDEs and the overall classification still require independent checking.
* A counterexample must give three functionally independent integrals including $H$ in the stated class with variable $B$ or $W$. Useful checks include the reduction when the leading symbols are dependent, the exceptional loci of the minors, and the local logarithmic branches. A failure in the proposed proof would reopen the relevant case even without an explicit counterexample.
