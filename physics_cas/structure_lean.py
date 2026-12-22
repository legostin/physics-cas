"""Exact action values, divided differences, and interval separation in Lean."""

from itertools import combinations_with_replacement

import sympy as sp

from .synthesis_lean import Proof, _real


class StructureProof(Proof):
    def finish(self):
        src = super().finish()
        return (
            "-- Static action samples and compiled interval inequalities.\n"
            "-- Translation from the physical model to these coefficients is external.\n"
            "import PhysicsCAS.Structure\n" + src.split("import PhysicsCAS\n", 1)[1]
        )

    def _functions(self, action, q, prefix):
        for i, j in combinations_with_replacement(range(q), 2):
            terms = []
            for mode in action["fields"]:
                a, b = mode["axis"][i], mode["axis"][j]
                if a and b:
                    terms.append(
                        f"({_real(mode['sign'])} * {_real(mode['strength'])} * "
                        f"{_real(a)} * {_real(b)} / (z + {_real(mode['mass_squared'])}))"
                    )
            for k, c in enumerate(action["contact"]):
                terms.append(f"{_real(c[i][j])} * z^{k}")
            fun = f"{prefix}{i}_{j}"
            self.blocks.append(
                f"noncomputable def {fun} (z : ℝ) : ℝ := " + (" + ".join(terms) or "0")
            )
            yield fun, i, j

    def dressed(self, index, samples, model):
        for fun, i, j in self._functions(model["core"], samples[0].center.rows, f"core{index}_"):
            equations = [
                f"{_real(model['ratio'])}^{k} * {fun} {_real(s.z)} = {_real(s.center[i, j])}"
                for k, s in enumerate(samples)
            ]
            self.claim(" ∧\n  ".join(equations), f"norm_num [{fun}]")

    def dressed_point(self, index, ratio, n, x, left, right, value):
        names, terms = [], []
        for i, a in enumerate(left):
            for j, b in enumerate(right):
                fun = f"core{index}_{min(i, j)}_{max(i, j)}"
                names.append(fun)
                terms.append(f"{_real(a)} * {_real(b)} * {fun} {_real(x)}")
        expr = " + ".join(terms)
        self.claim(
            f"{_real(ratio)} ^ ({n} : ℤ) * ({expr}) = {_real(value)}",
            f"norm_num [{', '.join(dict.fromkeys(names))}]",
        )

    def training(self, samples, result):
        for fun, i, j in self._functions(result["action"], samples[0].center.rows, "kernel"):
            equations = [f"{fun} {_real(s.z)} = {_real(s.center[i, j])}" for s in samples]
            self.claim(" ∧\n  ".join(equations), f"norm_num [{fun}]")

        # Cleared partial-fraction identity, valid also at a node.
        parts = []
        for i, w in enumerate(result["weights"]):
            terms = [f"(t + {_real(s.z)})" for j, s in enumerate(samples) if i != j]
            parts.append(f"{_real(w)} * " + " * ".join(terms))
        self.claim("∀ t : ℝ,\n    " + " +\n    ".join(parts) + " = 1", "intro t\n  ring")
        for cert in result["lower"]["monomials"]:
            i = cert["channel"]
            y = [s.center[i, i] for s in samples]
            error = [s.error[i, i] for s in samples]
            rows = [
                [
                    cert["sign"] * sp.Rational(w) * s.z**j
                    for s, w in zip(samples, result["weights"], strict=True)
                ]
                for j in range(len(cert["margins"]))
            ]
            lo = min(map(sp.Rational, cert["margins"]))
            if lo <= 0:
                raise ArithmeticError("Нет строгого зазора")
            self.mixture(y, error, rows, lo, None)

    def mixture(self, values, errors, rows, lo, hi):
        """Every convex combination. Normalized denominator coefficients are external."""
        variables = [f"y{i}" for i in range(len(values))]
        weights = [f"d{k}" for k in range(len(rows))]
        names, assumptions = [], []

        def assume(name, p):
            names.append(name)
            assumptions.append(p)

        for i, (v, e) in enumerate(zip(values, errors, strict=True)):
            assume(f"a{i}", f"{_real(v - e)} ≤ y{i}")
            assume(f"b{i}", f"y{i} ≤ {_real(v + e)}")
        for d in weights:
            assume("h" + d, f"0 ≤ {d}")
        assume("total", " + ".join(weights) + " = 1")
        args = " ".join(variables + weights)
        head = f"∀ {args} : ℝ,\n  " + " →\n  ".join(assumptions) + " →\n  "
        forms = [" + ".join(f"{_real(c)} * y{i}" for i, c in enumerate(row)) for row in rows]
        mix = " +\n  ".join(f"{d} * ({f})" for d, f in zip(weights, forms, strict=True))
        for sign, bound in ((1, lo), (-1, hi)):
            if bound is None:
                continue
            side = _real(bound)
            goal = f"{side} ≤ {mix}" if sign == 1 else f"{mix} ≤ {side}"
            steps = [f"intro {args} {' '.join(names)}"]
            for k, (f, row) in enumerate(zip(forms, rows, strict=True)):
                terms = [
                    f"{_real(abs(c))} * {'a' if c * sign > 0 else 'b'}{i}"
                    for i, c in enumerate(row)
                    if c
                ]
                rel = f"{side} ≤ {f}" if sign == 1 else f"{f} ≤ {side}"
                steps.append(
                    f"have l{k} : {rel} := by\n    linear_combination " + " + ".join(terms)
                )
                steps.append(f"have m{k} := mul_le_mul_of_nonneg_left l{k} hd{k}")
            comb = " + ".join(f"m{k}" for k in range(len(rows)))
            steps.append(f"linear_combination {comb} + {_real(-sign * bound)} * total")
            self.claim(head + goal, "\n  ".join(steps))

    def triple(self, z, h, a, b, c, d, lo, hi):
        u = f"A / ({_real(z)} + m)"
        v = f"A*r / ({_real(z)} + {_real(h)} + m)"
        w = f"A*r^2 / ({_real(z)} + 2*{_real(h)} + m)"
        goal = (
            f"∀ A r m : ℝ, 0 ≤ m → {_real(a)} ≤ {u} → {u} ≤ {_real(b)} →\n"
            f"  {_real(c)} ≤ {v} → {v} ≤ {_real(d)} →\n"
            f"  {_real(lo)} ≤ {w} ∧ {w} ≤ {_real(hi)}"
        )
        steps = (
            "intro A r m hm hu hu' hv hv'\n"
            f"  obtain ⟨f, eq, hf, hf'⟩ := Structure.ratio {_real(z)} {_real(h)} m A r "
            "(by norm_num) (by norm_num) hm\n"
            "  have hb := Structure.enclose (by norm_num) hu hu' (by norm_num) hv hv' hf hf' eq\n"
            "  norm_num at hb ⊢\n  exact hb"
        )
        self.claim(goal, steps)
