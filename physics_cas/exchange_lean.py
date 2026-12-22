"""Compile exact readings to proofs, with no user-supplied Lean fragments."""

from .bands import Unbounded, scale
from .synthesis_lean import Proof, _linear, _real


class ExchangeProof(Proof):
    def shift(self, rows, charges, direction, offset):
        def inner(v):
            return " + ".join(f"{_real(x)} * {_real(y)}" for x, y in zip(v, direction, strict=True))

        checks = [f"{_real(offset)} + ({inner(q)}) = 0" for q in charges.values()]
        checks.extend(f"{inner(r)} = 0" for r in rows)
        self.claim(" ∧\n  ".join(checks), "norm_num")

    def modes(self, charges, points, modes, groups):
        """Check reconstructed positive weights and both sets of observations."""

        def inner(a, b):
            return (
                "("
                + " + ".join(f"{_real(x)} * {_real(y)}" for x, y in zip(a, b, strict=True))
                + ")"
            )

        checks = [f"0 < {_real(m.denominator)}" for m in modes]
        for s, rows in groups.items():
            for j, p in enumerate(points[s]):
                terms = [
                    f"{_real(m.axis[j])} * ({_real(m.universal)} + {inner(m.axis, charges[s])}) / {_real(m.denominator)}"
                    for m in modes
                ]
                checks.append(f"{' + '.join(terms) or '0'} = {_real(p)}")
            for r in rows:
                y = inner(r.band.row, points[s])
                checks.extend([f"{_real(r.band.lo)} ≤ {y}", f"{y} ≤ {_real(r.band.hi)}"])
        self.claim(" ∧\n  ".join(checks), "norm_num")

    def shared_witness(self, groups, direction, strengths):
        args = [f"a{j}" for j in range(len(groups))] + [f"z{j}" for j in range(len(direction))]
        values = ", ".join(map(_real, [*(strengths[s] for s in groups), *direction]))
        checks = []
        for j, readings in enumerate(groups.values()):
            for r in readings:
                b = r.band
                y = f"a{j} * ({_linear(b.row)})"
                checks.extend([f"{_real(b.lo)} ≤ {y}", f"{y} ≤ {_real(b.hi)}"])
        body = " ∧\n    ".join(checks)
        self.claim(f"∃ {' '.join(args)} : ℝ,\n    {body}", f"refine ⟨{values}, ?_⟩\n  norm_num")

    def minor(self, terms):
        n = len(terms[0][0].band.row)
        args = " ".join(f"z{i}" for i in range(n))
        products = [
            f"{_real(c)} * (a * ({_linear(x.band.row)})) * (b * ({_linear(y.band.row)}))"
            for x, y, c in terms
        ]
        self.claim(f"∀ a b {args} : ℝ, {' + '.join(products)} = 0", f"intro a b {args}\n  ring")

    def relation(self, group, coefficients):
        n = len(group[0].band.row)
        args = " ".join(f"z{i}" for i in range(n))
        terms = [
            f"{_real(c)} * ({_linear(r.band.row)})"
            for r, c in zip(group, coefficients, strict=True)
        ]
        self.claim(f"∀ {args} : ℝ, {' + '.join(terms)} = 0", f"intro {args}\n  ring")

    def feasible(self, region):
        self.use(region)
        if region.contradiction is not None:
            self.upper((0,) * region.size, -1, region.contradiction)
        else:
            values = ", ".join(map(_real, region.point))
            self.claim(
                f"∃ {self.z} : ℝ, {self.assumption}",
                f"refine ⟨{values}, ?_⟩\n  norm_num [{self.domain}]",
            )

    def interval(self, region, row, result):
        self.use(region)
        if isinstance(result, Unbounded):
            self.unlimited(row, result.direction)
            return
        lo, hi = result.lo, result.hi
        self.upper(scale(row, -1), -lo.value, lo.weights, lo.point)
        self.upper(row, hi.value, hi.weights, hi.point)

    def action(self, metric, slopes, masses, readings, values):
        # Begin with the supplied logarithmic derivatives, before evaluating products.
        claims = []
        for r in readings:
            response = (
                " + ".join(
                    f"{_real(c)} * {_real(d)}" for c, d in zip(r.band.row, slopes, strict=True) if c
                )
                or "0"
            )
            lhs = f"2 * 10^12 * {_real(masses[r.source])} * ({response}) / {_real(metric)}"
            y = values[r.name]
            claims.append(f"{lhs} = {_real(y)}")
            if r.band.lo <= y <= r.band.hi:
                claims.extend(
                    [f"{_real(r.band.lo)} ≤ {_real(y)}", f"{_real(y)} ≤ {_real(r.band.hi)}"]
                )
            elif y < r.band.lo:
                claims.append(f"{_real(y)} < {_real(r.band.lo)}")
            else:
                claims.append(f"{_real(r.band.hi)} < {_real(y)}")
        self.claim(" ∧\n  ".join(claims), "norm_num")
