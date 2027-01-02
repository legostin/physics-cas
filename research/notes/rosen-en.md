# 116 · Can neutral geodesics separate three Einstein–Maxwell plane waves?

[Full study in Russian](../116-rosen.md) · [Lean certificate](../../examples/rosen/demo.lean) · [Plot](../../reports/rosen/signals.svg) · [Inputs](../../examples/rosen/demo.toml)

Fix the entry and exit frames of a finite slab. Observe the entire map of crossing neutral particles, including light, from entry data to exit position, velocity and elapsed affine parameter. We construct three different Ricci profiles with the same map and solve a one-point discrimination problem for them.

## Finite repetition

Write $a=\operatorname{sech}s$ and $w=A\sin^{2k}(ns)$ on $[0,\pi]$, with positive integers $k,n$. Take

$$
g=a^2(-2\,ds\,dv+e^{2w}dX^2+e^{-2w}dY^2),\qquad F=a e^w E\,ds\wedge dX.
$$

With $\Lambda=0$ and $R_{ij}=2(F_{ik}F_j{}^k-g_{ij}F_{kl}F^{kl}/4)$, the field equations reduce to $E^2=1-(w')^2$. The field is null and source free. Put $H(x)=4k^2A^2x^{2k-1}(1-x)$ and $c=(2k-1)/(2k)$. A real field exists exactly for $n^2 H(c)\le1$. At equality a signed square root uses $H(c)-H(x)=(c-x)^2 Q(x)$ with $Q>0$ on the unit interval. This removes a cusp.

The three cyclic momenta are $L=a^2\dot s\ne0$, $P=a^2e^{2w}\dot X$ and $B=a^2e^{-2w}\dot Y$, up to sign convention. Normalize the tangent to squared norm $-\mu^2$. Let $I_\pm=\int_0^\pi e^{\pm2w}ds$ and $T=\tanh\pi$. Then

$$
(\Delta X,\Delta Y,\Delta v,\Delta\lambda)=
\left(\frac{P I_-}L,\frac{B I_+}L,
\frac{P^2 I_-+B^2 I_++\mu^2 T}{2L^2},\frac{T}L\right).
$$

Both integrals are independent of $n$ by periodicity. The profile and its first derivative vanish at each boundary. The [geodesic equations](../../PhysicsCAS/RosenMotion.lean) use the same connection as the [field equations](../../PhysicsCAS/RosenField.lean).

For $k=2$ and $A=1/4$ exactly $n=1,2,3$ are possible. At $n=4$ the minimum required value of $E^2$ is $-11/16$. The optical-time means of $a^4 R_{ij}\dot\gamma^i\dot\gamma^j/(2L^2)$ for the three solutions are $123/128,27/32,83/128$. They describe normalized Ricci focusing in a common clock. They have no interpretation here as gravitational energy fractions.

## A single internal observation

The reading is $f_n=1-n^2H(\sin^2(ns))$. It is polynomial in $x=\sin^2s$. Maximize the minimum absolute pairwise difference over $[0,1]$. A rational witness, an interval cover and derivative signs certify a **unique** maximizing $x$ at the sole root of $f_1-2f_2+f_3=0$ in $(1/8,3/16)$. In optical time the two mirror placements are $s/\pi\approx0.134310,0.865690$. The optimal gap lies strictly above $0.30359330$ and at most at $0.3035933125$. Closed additive error bands of radius $0.150$ can be separated. With radius $0.152$ every location fails for at least one pair, as in the [second proof](../../examples/rosen/noisy.lean). Placement and calibration are assumed exact.

The Python search works for arbitrary lists of rational polynomials within the [documented size limits](../../docs/rosen.md). It checks the Bernstein cover using rational interpolation and emits proofs of the bounds and noise classification. The crossing test for three curves is sufficient for uniqueness. Run `scripts/rosen --replay` for the offline controls, or `scripts/rosen --verify` with the local Lean installation to rebuild and check all twelve certificates.

## Scope

[OpenAI's high-frequency vacuum example](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Vacuum-gravitational-collapse-III-Vacuum-waves-and-the-focusing-of-light-December-30-2026/build/main.tex#L257-L301) prompted this question. Our [separate numerical check](../../reports/rosen/source.json) reproduces the two plot panels only. Our finite repetitions have a nonzero Maxwell field. The construction uses a finite slab without an imposed exterior, asymptotic flatness, charged probes or claims about cosmic censorship. Related work includes [Balakin, van Holten and Kerner](https://arxiv.org/abs/gr-qc/0009016) on combined waves and [Harte et al.](https://arxiv.org/abs/2407.00174) on memory tensors. Priority of this specific construction and sensor result has not been established.
