# 002B · A local rigidity argument for quadratic integrals in a planar magnetic field

**Status.** Complete analytical argument proposed for independent review. This proof avoids the jet determinant, normal forms of pairs, and the case-by-case integrations in the [first proof](002-magnetic.md). The two proofs share the determining equations. Formal verification covers only the parts itemized below. Scientific priority and external acceptance remain open.

## Statement

Let $\Omega\subset\mathbb R^2$ be a connected open set and $B,W$ real smooth functions there, with $B$ not identically zero. Use unit mass and mechanical momenta $P,Q$ with $\{x,P\}=\{y,Q\}=1$, $\{P,Q\}=-B$, and other elementary brackets zero up to antisymmetry. Put

$$
H=\tfrac12(P^2+Q^2)+W(x,y).
$$

**Claim.** If $H$ and two other autonomous smooth integrals, each polynomial of degree at most two in $P,Q$, are functionally independent on a nonempty open set, then $B,W$ are constant. Conversely, constant $B\ne0$ and constant $W$ suffice. The integrals are required to commute with $H$ for all momenta, with no condition on their mutual bracket.

This addresses the classical all-energy question on [pp. 59 and 76 of Ekelchik and Marchesiello (2026)](https://arxiv.org/pdf/2604.20465#page=20). The sign convention is the one used there. For earlier work see [Bérubé and Winternitz (2004)](https://arxiv.org/abs/math-ph/0311051). There are no assumptions of analyticity on the fields or of global angle coordinates. All complex functions below are a notation for **real** coefficient pairs on the plane.

## 1. Reduction to two independent symbols

Write

$$
I=A P^2+T P Q+C Q^2+uP+vQ+m,\qquad S=A-C.
$$

We use $z=x+iy$, $\partial=(\partial_x-i\partial_y)/2$ and $\bar\partial=(\partial_x+i\partial_y)/2$. Define $q=S+iT$ and $w=u+iv$. Differentiating $I$ along
$\dot x=P,\ \dot y=Q,\ \dot P=-W_x-BQ,\ \dot Q=-W_y+BP$
and comparing coefficients gives

$$
\begin{aligned}
&A_x=C_y=0,\quad A_y=-T_x,\quad C_x=-T_y,\\
&u_x=-TB,\quad v_y=TB,\quad u_y+v_x=2SB,\\
&m_x=2A W_x+T W_y-Bv,\quad m_y=T W_x+2C W_y+Bu,\\
&u W_x+v W_y=0.
\end{aligned} \tag{1}
$$

The first line implies $\bar\partial q=0$ since $S_x=T_y,\ S_y=-T_x$. Moreover $T_{xx}=-A_{yx}=0$, so $\partial^2 q$ is real. A real-valued holomorphic function is constant on a connected open set. Thus $q$ is a complex polynomial of degree at most two with real quadratic coefficient. In particular $\partial^3 q=0$. The kernel of the map from leading symbols to $q$ is exactly the constant multiples of the kinetic energy, since $T=0,\ A=C$ force $A,C$ constant.

We may arrange two integrals with $q_1,q_2$ independent over the **real constants**. If the original pair is dependent modulo the kinetic energy, a constant linear combination with $H$ gives a nonconstant first-order integral $J$. A position-only integral would be constant by the two arbitrary velocities. Use $J^2$ and the remaining integral. If their symbols are also dependent modulo the kinetic energy, subtract constant multiples of $J^2$ and $H$ from the latter to obtain another first-order integral $G$. Functional independence precludes a constant relation between $J,G,1$. Use $J^2,JG$. Indeed, if their linear symbols $J_1,G_1$ obey

$$
J_1(\alpha J_1+\beta G_1)=\gamma(P^2+Q^2),
$$

take a nonzero momentum in the kernel of $J_1$ at a point where this linear form is nonzero. This forces $\gamma=0$. The linear coefficients of a first-order integral solve $u_x=v_y=u_y+v_x=0$ and hence are affine, of the form $(a y+b,-a x+c)$ with constants on $\Omega$. Thus $\alpha J_1+\beta G_1=0$ everywhere by the polynomial identity on a nonempty open set, and $\alpha J+\beta G$ is constant. This forces $\alpha=\beta=0$. The same perpendicular-momentum argument shows that the symbol of $J^2$ is nonzero modulo energy. We need only the existence of the new pair with independent symbols.

The second line of (1) is equivalent to

$$
\bar\partial w_j=iB q_j,\qquad
\partial w_j+\bar\partial\overline{w_j}=0,\qquad j=1,2. \tag{2}
$$

## 2. The local obstruction

**Lemma.** For two symbols independent over the real constants as above, the vectors $w_1,w_2$ cannot be real-collinear throughout an open patch where $B$ is nowhere zero.

Suppose otherwise. Shrink the patch to a disk with $w_1\ne0$. Such a disk exists by (2) and $q_1\not\equiv0$. Write $w_2=\lambda w_1$ with $\lambda$ real and put

$$
F=q_2 w_1-q_1 w_2.
$$

The function $F$ is holomorphic by (2), since $q_2(iBq_1)-q_1(iBq_2)=0$. Also

$$
(\bar\partial\lambda)w_1^2=iBF,\qquad
\operatorname{Re}\big((\bar\partial\lambda)\overline{w_1}\big)=0. \tag{3}
$$

The second identity follows by subtracting $\lambda$ times the divergence equation for $w_1$ from that for $w_2$. If $F$ vanished identically on the disk, $\lambda$ would be constant and $q_2=\lambda q_1$ there, contradicting polynomial independence. Shrink once more to a disk where $F$ and $\bar\partial\lambda$ never vanish. By (3), $F/w_1^3=(\bar\partial\lambda)/(iBw_1)$ is real and nonzero.

Choose a local holomorphic cube root $f^3=F$ with $w_1/f$ real at one point. This is possible since $F/w_1^3$ is real. The quotient stays real by continuity. The preimage of the nonzero real axis under cubing consists of six disjoint rays, and the disk is connected. Then $w_2/f$ is real too. Define

$$
D=f\partial,\qquad \bar D=\bar f\bar\partial,\qquad
L=(w_1\bar f,w_2\bar f),\qquad
A=\frac{1}{F}\begin{pmatrix}q_2\\-q_1\end{pmatrix}.
$$

Here $L$ is a real row, and $A$ now denotes a holomorphic column. By (2) and the product rule,

$$
(D+\bar D)L=0,\qquad L A=\bar f. \tag{4}
$$

For example $D(w_j\bar f)=f\bar f\,\partial w_j$, and the conjugate gives the other term because $w_j\bar f$ is real. Write $g'=Dg$ for holomorphic $g$. Repeated application of $D+\bar D$ to (4) yields

$$
L A^{(n)}=\overline{f^{(n)}}\qquad(n=0,1,2). \tag{5}
$$

We use a simple cancellation rule. If a holomorphic column $Z$ satisfies $LZ=0$ throughout an open disk, then $Z=0$ there. Indeed $Z_1+\lambda Z_2=0$. Applying $\bar\partial$ gives $(\bar\partial\lambda)Z_2=0$, and (3) on the smaller disk gives the result.

Put $r=f'/f=\partial f$. We distinguish two cases for the two columns $A,A'$.

### Case I. They are independent over the complex numbers at some point

Pass to a disk on which the determinant is nonzero. Write $A''=a A'+b A$ for holomorphic functions $a,b$. By (5),

$$
\overline{f''}=a\overline{f'}+b\bar f.
$$

Apply $D$ to obtain $0=L(a'A'+b'A)$. The cancellation rule and column independence give $a'=b'=0$. Thus $a,b$ are constants and

$$
r'=\bar a r+\bar b-r^2. \tag{6}
$$

In particular $r$ cannot be constant on this disk. Otherwise (5) and cancellation applied to $A'-\bar r A$ give dependent columns.

On the other hand, $\partial^3(f^3 A)=0$ because its two entries before differentiation are $q_2,-q_1$. Using $\partial=f^{-1}D$ gives

$$
\begin{aligned}
\partial(f^3 A)&=f^2(3rA+A'),\\
\partial^2(f^3 A)&=f(UA+VA'),\\
U&=6r^2+3r'+b,\qquad V=5r+a,\\
\partial^3(f^3 A)&=(rU+U'+bV)A+(U+rV+V'+aV)A'.
\end{aligned}
$$

The coefficient of $A'$ must vanish. Substitution of (6) gives

$$
3r^2+(6a+8\bar a)r+a^2+b+8\bar b=0. \tag{7}
$$

A continuous function on a connected disk with values in the finite root set of this nonzero polynomial must be constant. This contradicts the preceding paragraph.

### Case II. They are dependent at every point

The column $A$ is never zero by (4). On a smaller disk choose a nonzero component and write $A'=a A$ with $a$ holomorphic. By (5), $a=\overline{f'/f}=\bar r$, hence $r$ is constant because both $r$ and its conjugate are holomorphic. Now

$$
\partial^2(f^3 A)=f(3r+\bar r)(2r+\bar r)A. \tag{8}
$$

If $r\ne0$, both scalar factors in parentheses are nonzero by their moduli. The left side is a **constant real column**, since both quadratic coefficients are real. It is also nonzero by (8). This forces $q_2,-q_1$ to satisfy a constant real linear relation, which is impossible.

If $r=0$ then $f,A,q_1,q_2,F$ are all constant. The two complex constants $q_1,q_2$ are real-linearly independent. Hence the two components of $A$ are also real-linearly independent. The real row $L$ is uniquely determined by $LA=\bar f$, so it must be constant. This contradicts $L_2/L_1=\lambda$ and $\bar\partial\lambda\ne0$. This proves the lemma.

## 3. Recovering the fields

Where the two real vectors $w_1,w_2$ are independent, the last equation of (1) makes $\nabla W=0$ in a neighbourhood. The two equations for $m$ there give $\operatorname{div}(B w_j)=0$ by equality of mixed derivatives, with $w_j$ viewed as a real vector. As each $w_j$ is divergence-free, both annihilate $B$, so $\nabla B=0$ too.

The lemma makes these points dense in $\{B\ne0\}$. Continuity gives both zero gradients throughout that set. To handle zeros of $B$, choose any value $b_0\ne0$ attained on $\Omega$. The level set $B=b_0$ is closed relative to $\Omega$ and open there because $B$ is locally constant wherever nonzero. Connectedness makes it all of $\Omega$. Hence $B$ and then $W$ are constant everywhere.

Conversely, with $B$ a nonzero constant and $W$ constant, $P+By$ and $Q-Bx$ are conserved. Together with $H$ their Jacobian has rank three away from zero momentum, since two of its minors are $B^2 P$ and $B^2 Q$ up to ordering. This proves both directions under the stated assumptions.

## 4. Scope of machine verification

The proof above is intended to be read independently of computation. The formal checks use Lean 4 and Mathlib. They are partial, with no assumption that a computer search is complete.

**From the flow.** [Transport](../PhysicsCAS/Magnetic/Transport.lean) differentiates the quadratic observable and obtains all ten coefficient equations (1) by cubic interpolation. [Compatibility](../PhysicsCAS/Magnetic/Compatibility.lean) derives the curl condition. [Rigidity](../PhysicsCAS/Magnetic/Rigidity.lean) proves the pointwise implication from a nonzero determinant to both gradients vanishing, and the global conclusion given the local obstruction. The latter uses the equivalent observation that the derivative of $B^2$ vanishes even at a zero of $B$.

**The two local cases.** [Local](../PhysicsCAS/Magnetic/Local.lean) checks the end of each branch. In Case I it takes the scalar differential equations with constant $a,b$, independence of $A,A'$, the normalized first-derivative row identity, and failure of complex differentiability of $\lambda$. It differentiates $f^3 A$ three times, derives (7), proves constancy on the disk, and reconstructs a forbidden holomorphic quotient for $\lambda$. In Case II it takes constant $r$, the differential equations for the components, the real constant second derivatives, real independence of the symbols, the row identity, and variation of $L$. It proves (8) and derives a contradiction both for $r=0$ and for $r\ne0$.

**Manual bridges.** The reduction when the original symbols are dependent, the passage to complex notation, the choice of a disk and a cube root, the cancellation rule and the derivation of the constant-coefficient equations are justified in the text. These steps are not linked into a single end-to-end Lean theorem. The negative tests alter the magnetic sign and a sign in each of (7) and (8). Lean must reject all three changes.

**Reproduction.** See the [source repository](https://github.com/legostin/physics-cas), [axiom audit](../examples/MagneticRigidity.lean) and [integration tests](../tests/lean_checks.py). The original [real-variable proof](002-magnetic.md) gives a separate calculation to check the local obstruction.

## References

1. T. Ekelchik and A. Marchesiello. [Superintegrable 2D systems in magnetic fields with a parabolic type integral](https://arxiv.org/abs/2604.20465). Open Communications in Nonlinear Mathematical Physics 6, 57-79 (2026). DOI 10.46298/ocnmp.18305.

2. J. Bérubé and P. Winternitz. [Integrable and superintegrable quantum systems in a magnetic field](https://arxiv.org/abs/math-ph/0311051). Journal of Mathematical Physics 45, 1959-1973 (2004). DOI 10.1063/1.1695447.
