"""Generate upper bounds in a second arithmetic and join them to a pressure proof."""

import sympy as sp

from . import mixtures, mixtures_lean
from .layered_lean import CHECK, Calculation, exact
from .synthesis_lean import Proof, _real
from .transfer_geometry import geometry
from .validated import Unresolved


class TransferProof(Proof):
    def __init__(self, base):
        self.blocks, self.claims = list(base.blocks), list(base.claims)
        self.base_count = len(self.claims)

    def finish(self):
        if len(self.claims) == self.base_count:
            raise ValueError("Для выбранного фильтра нет сертификата Lean")
        return (
            super()
            .finish()
            .replace(
                "import PhysicsCAS\n",
                "import PhysicsCAS\nimport PhysicsCAS.Transfer\nopen Layered\n",
            )
            .replace("maxHeartbeats 2500000", "maxHeartbeats 14000000", 1)
        )

    def certify(self, data, rows, rates, rate, gain, source, apparatus, charge):
        step = rows[1][0] - rows[0][0]
        calc = Calculation()
        args = [f"-{_real(step)} * {_real(m)}" for m in [*rates, rate]]
        r, s, t = [calc.exp(expr, -step * m) for expr, m in zip(args, [*rates, rate], strict=True)]
        delta = calc.mul(calc.mul(calc.sub(r, t), calc.sub(t, s)), calc.sub(exact(1), t))
        if delta.lo <= 0:
            raise Unresolved()
        prod, total = calc.mul(r, s), calc.add(r, s)
        coefficients = [
            calc.sub(exact(0), prod),
            calc.add(total, prod),
            calc.sub(exact(0), calc.add(exact(1), total)),
            exact(1),
        ]

        def budget(sign):
            terms = [
                calc.term(calc.times(a, sign), y, e)
                for a, (_, y, e) in zip(coefficients, rows, strict=True)
            ]
            return calc.add(calc.add(calc.add(terms[0], terms[1]), terms[2]), terms[3])

        pos, neg = budget(1), budget(-1)
        cap = sp.ceiling(max(pos.hi, neg.hi) * 10**5 / delta.lo) / 10**5
        ratios = " ".join(f"(Real.exp ({x}))" for x in args)
        values = " ".join(_real(row[j]) for j in (1, 2) for row in rows)

        def conditions(amplitude):
            return "\n  ".join(
                f"|Transfer.signal {ratios} a b c {amplitude} {i} - {_real(y)}| ≤ {_real(e)} →"
                for i, (_, y, e) in enumerate(rows)
            )

        index = len(self.claims)
        self.claim(
            f"∀ a b c f : ℝ,\n  {conditions('f')}\n  |f| ≤ {_real(cap)}",
            "\n  ".join(
                [
                    "intro a b c f h0 h1 h2 h3",
                    *calc.lines,
                    f"exact Transfer.bound {delta.name} {pos.name} {neg.name}{CHECK * 4}",
                    *(
                        f"  (Transfer.noisy {ratios} a b c f {_real(d)} {values} h0 h1 h2 h3)"
                        for d in (1, -1)
                    ),
                ]
            ),
        )
        result = {
            "status": "LOCAL",
            "claim": self.claims[index],
            "at_nm": str(rows[0][0]),
            "cap_fN": str(cap),
        }
        if not source:
            return result
        problem, _ = mixtures.parse(data["mixtures"])
        try:
            formula, floor, steps = geometry(
                apparatus, charge, rate, rows[0][0] - problem.rows[0][0]
            )
        except Unresolved:
            return result
        self.blocks.append(f"noncomputable def conversion : ℝ :=\n  {formula}")
        geometry_id = len(self.claims)
        self.claim(f"{_real(floor)} ≤ conversion", steps)
        result.update(conversion=self.claims[-1], transfer_floor=str(floor))
        lower_id = len(self.claims)
        premises, names, lower = mixtures_lean._compile(problem, source, self)
        if floor <= 0:
            return result
        limit = (sp.floor(cap * 10**5 / (floor * lower)) + 1) / 10**5
        self.claim(
            f"""{premises}
  ∀ a b c g : ℝ,
  {conditions("(g*conversion*v)")}
  |g| < {_real(limit)}""",
            f"""intro {names} a b c g h0 h1 h2 h3
  apply lt_of_not_ge
  intro hg
  have lower := check{lower_id} {names}
  have hk := le_trans check{geometry_id} (le_abs_self conversion)
  have upperBound := check{index} a b c (g*conversion*v) h0 h1 h2 h3
  exact Transfer.incompatible lower upperBound hg hk{CHECK * 3}""",
        )
        result.update(
            status="INCOMPATIBLE" if gain >= limit else "BOUNDED",
            joint=self.claims[-1],
            strict_gain_ceiling=str(limit),
        )
        return result
