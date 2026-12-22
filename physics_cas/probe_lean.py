"""Lean certificates for projection duals and continuum separation."""

import itertools
from fractions import Fraction as Q

from .contrast import dot
from .synthesis_lean import Proof, _dual, _linear, _real


class ProbeProof(Proof):
    def finish(self):
        src = super().finish()
        return (
            "-- Rational projections, interval and polynomial certificates.\n"
            "-- Compilation of the observations and model classes is external.\n"
            "import PhysicsCAS.Probes\n" + src.split("import PhysicsCAS\n", 1)[1]
        )

    def bound(self, faces, goal, limit, prices):
        used = [(a, b, p) for (a, b), p in zip(faces, prices, strict=True) if p]
        if not used:
            if any(goal) or limit:
                raise ArithmeticError("Пустой сертификат")
            self.claim("True", "trivial")
            return
        weights = [p for _, _, p in used]
        if (
            min(weights) < 0
            or any(dot(weights, (a[j] for a, _, _ in used)) != v for j, v in enumerate(goal))
            or dot(weights, (b for _, b, _ in used)) != limit
        ):
            raise ArithmeticError("Неверный сертификат границы")
        z = " ".join(f"z{i}" for i in range(len(goal)))
        hs = " ".join(f"h{i}" for i in range(len(used)))
        terms = [f"{_linear(row)} ≤ {_real(b)}" for row, b, _ in used]
        terms.append(f"{_linear(goal)} ≤ {_real(limit)}")
        self.claim(f"∀ {z} : ℝ, " + " →\n  ".join(terms), f"intro {z} {hs}\n  {_dual(weights)}")

    def infeasible(self, columns, bounds, prices):
        faces = list(zip(zip(*columns, strict=True), bounds, strict=True))
        n = len(columns)
        extra = [dot(prices, c) for c in columns]
        for j in range(n):
            faces.append((tuple(-int(i == j) for i in range(n)), 0))
        self.bound(faces, (0,) * n, dot(prices, bounds), [*prices, *extra])

    def curve(self, rows, z, mean, sign, pieces, const, pad, prices, outer):
        # Check every polynomial on the entire interval. Split convex
        # quadratics at their minima to obtain positive Bernstein controls.
        for left, right, a, b, c in pieces:
            split = [left, right]
            if a > 0 and left < -b / (2 * a) < right:
                split.insert(1, -b / (2 * a))
            for l, r in itertools.pairwise(split):
                goal = (
                    f"∀ t : ℝ, {_real(l)} ≤ t → t ≤ {_real(r)} →\n"
                    f"  0 ≤ {_real(a)}*t*t+{_real(b)}*t+{_real(c)}"
                )
                if goal not in self.checked:
                    self.checked.add(goal)
                    self.claim(goal, "intro t hl hr\n  apply Probes.segment hl hr <;> norm_num")
        if const < 0:
            raise ArithmeticError("Нарушена постоянная часть оценки")
        # Variables are the response at each reading, the common nuisances,
        # and the target. The final inequality is the integrated dual slack.
        n = len(rows)
        w = len(rows[0].bias)
        target = (0,) * (n + w) + (sign,)
        faces = []
        coeff = []
        dual = [Q(0)] * (n + w + 1)
        for i, r in enumerate(rows):
            f = r.probe.left[0] * r.probe.right[0]
            row = [Q(int(i == j)) * f for j in range(n)] + list(r.bias) + [0]
            faces.extend([(row, r.hi), ([-v for v in row], -r.lo)])
            p, q = prices[2 + 2 * i : 4 + 2 * i]
            coeff.extend([p, q])
            for j, v in enumerate(row):
                dual[j] += (p - q) * v
        for i in range(w):
            b = dual[n + i]
            s = 1 if b <= 0 else -1
            faces.append(([s * int(j == n + i) for j in range(n + w + 1)], 1))
            coeff.append(abs(b))
            dual[n + i] = 0
        cut = tuple(v - t for v, t in zip(target, dual, strict=True))
        faces.append((cut, prices[0] - prices[1] + pad))
        coeff.append(Q(1))
        self.bound(faces, target, outer, coeff)

    def __init__(self):
        super().__init__()
        self.checked = set()

    def point(self, faces, coeff):
        claims = []
        for row, b in faces:
            expr = " + ".join(f"{_real(u)} * {_real(v)}" for u, v in zip(row, coeff, strict=True))
            claims.append(f"{expr} ≤ {_real(b)}")
        self.claim(" ∧\n  ".join(claims), "norm_num")

    def check_value(self, a, b, c, coeff, val):
        k, l = coeff
        self.claim(
            f"{_real(a)} + {_real(b)} * {_real(k)} + {_real(c)} * {_real(l)} = {_real(val)}",
            "norm_num",
        )

    def incompatible(self, box, pair, poly, margin):
        params = [
            f"({_real(l)} + {_real(h - l)}*{t})" for (l, h), t in zip(box, "abc", strict=True)
        ]
        w, p, q = params

        def cleared(r):
            z, y = map(_real, r)
            pz, qz = f"({p}+{z})", f"({q}+{z})"
            x = f"({w}*{p}*{pz}*{qz}^2 + (1-{w})*{q}*{qz}*{pz}^2 - {y}*{pz}^2*{qz}^2)"
            e = f"({z}*({w}*{p}*{qz}^2 + (1-{w})*{q}*{pz}^2))"
            return x, e

        x, u = cleared(pair[0])
        y, v = cleared(pair[1])
        head = "∀ a b c k : ℝ, " + " → ".join(f"{t} ∈ Set.Icc (0:ℝ) 1" for t in "abc")
        goal = f"{head} →\n  {x} ≤ k*{u} →\n  k*{v} ≤ {y} → False"
        steps = [
            "intro a b c k ha hb hc h1 h2",
            "have ha0 := ha.1",
            "have ha1 := ha.2",
            "have hb0 := hb.1",
            "have hc0 := hc.1",
            f"have hw : 0 ≤ 1-{w} := by linarith",
            f"have hu : 0 ≤ {u} := by positivity",
            f"have hv : 0 ≤ {v} := by positivity",
            "refine Probes.incompatible hu hv ?_ h1 h2",
            f"have gap : 0 < {_real(margin)} := by norm_num",
        ]
        combo = ["gap"]
        for (i, j, l), c in poly.terms():
            if i + j + l == 0:
                continue
            side = 1 if c > 0 else 2
            combo.append(f"{_real(abs(c))} * (Probes.monomial ha hb hc {i} {j} {l}).{side}")
        steps.append("linear_combination " + " +\n    ".join(combo))
        self.claim(goal, "\n  ".join(steps))

    def chord(self, lo, hi, z, k, l, alpha, beta, d, b, c, lower, factor, bound):
        # After multiplication by (1+z u)^3 the chord error factors
        # exactly as (u-lo)(hi-u) times a quadratic.
        s = f"({_real(z)}*u)"
        den = f"(1+{s})"
        goal = (
            f"∀ u : ℝ, {_real(lo)} ≤ u → u ≤ {_real(hi)} →\n"
            f"  ({den}^2-{_real(k)}*{s}*{den}+{_real(l)}*{s}^2)/{den}^3 ≤ "
            f"{_real(alpha)} - {_real(beta)}*u"
        )
        steps = (
            "intro u hl hr\n"
            f"  have pos : 0 < {den} := by linarith\n"
            "  apply (div_le_iff₀ (pow_pos pos 3)).mpr\n"
            f"  have hq : 0 ≤ {_real(d)}*u*u+{_real(b)}*u+{_real(c)} := by\n"
            "    apply Probes.segment hl hr <;> norm_num\n"
            "  linear_combination mul_nonneg (mul_nonneg (sub_nonneg.mpr hl) "
            "(sub_nonneg.mpr hr)) hq"
        )
        self.claim(goal, steps)
        self.claim(
            f"∀ u y : ℝ, {_real(lower)} ≤ y → y ≤ {_real(alpha)} - {_real(beta)}*u → "
            f"{_real(factor * (1 + k))} * u ≤ {_real(bound)}",
            "intro u y h1 h2\n  linear_combination "
            f"{_real(factor * (1 + k) / beta)} * h1 + {_real(factor * (1 + k) / beta)} * h2",
        )

    def witness(self, rows, action):
        """Check every projected observation with the same exported fields."""
        bias = list(map(Q, action["bias"]))
        for r in rows:
            p = r.probe
            terms = []
            for f in action["fields"]:
                a = dot(p.left, f["axis"])
                b = dot(p.right, f["axis"])
                terms.append(
                    f"{_real(f['sign'])} * {_real(f['strength'])} * "
                    f"{_real(a)} * {_real(b)} / ({_real(p.z)} + {_real(f['mass_squared'])})"
                )
            for k, m in enumerate(action["contact"]):
                a = sum(
                    x * y * Q(m[i][j]) for i, x in enumerate(p.left) for j, y in enumerate(p.right)
                )
                terms.append(f"{_real(a)} * {_real(p.z)}^{k}")
            terms.extend(f"{_real(x)} * {_real(y)}" for x, y in zip(bias, r.bias, strict=True))
            expr = " + ".join(terms) or "(0:ℝ)"
            self.claim(f"{_real(r.lo)} ≤ {expr} ∧\n  {expr} ≤ {_real(r.hi)}", "norm_num")
