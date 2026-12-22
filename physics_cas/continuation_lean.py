"""Exact real claims for continuation LPs, endpoint filters and density moments."""

from fractions import Fraction as Q
from math import factorial

from .contrast import dot
from .relation_lean import RelationProof, _sum
from .synthesis_lean import _real


class ContinuationProof(RelationProof):
    def finish(self):
        return (
            "-- The map, interval enclosure and assembly of LP rows are external.\n"
            "-- Real inequalities, kernel moments and dual arithmetic are checked here.\n"
            "import PhysicsCAS.Continuation\n"
            + super().finish().split("import PhysicsCAS.Relations\n", 1)[1]
        )

    def facts(self, facts):
        for i in range(0, len(facts), 10):
            goal = " ∧\n  ".join(facts[i : i + 10])
            if goal not in self.checked:
                self.checked.add(goal)
                self.claim(goal, "norm_num")

    def region(self, region, result):
        c = result["necessary"]
        faces = region.constraints(c["level"], False)
        bound = Q(c["bound"])
        rows = list(faces.values())
        weights = [Q(c["prices"].get(k, 0)) for k in faces]
        goal = (Q(0),) * (region.n - 1) + (Q(-int(c["kind"] == "LOWER")),)
        for j, col in enumerate(zip(*(r for r, _ in rows), strict=True)):
            w = dot(weights[: len(faces)], col) - goal[j]
            if w:
                rows.append((tuple(-int(k == j) for k in range(region.n)), Q(0)))
                weights.append(w)
        self.bound(rows, goal, -bound, weights)
        if result["status"] == "EXCLUDED":
            self.facts([f"{int(c['kind'] == 'LOWER')} < {_real(bound)}"])
        w = result.get("sufficient")
        if not w:
            return
        x = list(map(Q, [*w["weights"], *w["tail"], w["factor"]]))
        facts = [f"0 ≤ {_real(v)}" for v in x if v]
        for row, b in region.constraints(w["level"], True).values():
            lhs = _sum(f"{_real(a)}*{_real(v)}" for a, v in zip(row, x, strict=True) if a and v)
            facts.append(f"{lhs} ≤ {_real(b)}")
        if result["status"] == "WITNESS":
            facts.append(f"{_real(x[-1])} ≤ 1")
        self.facts(facts)

    def kernel(self, scale, alpha, beta, slopes, result):
        lo, mid, hi = map(Q, result["ratio"])
        self.facts(
            [
                f"{_real(slopes[1][i])}/{_real(slopes[0][2 - i])} = {_real(v)}"
                for i, v in enumerate((lo, mid, hi))
            ]
        )
        for p in result["programs"].values():
            rejected = p["rejected_by"]
            ratio = _real(p["scale"])
            delta = _real(len(p["averages"]))
            moment = _real(p["moment"])
            factors = " * ".join([ratio] + [f"({_real(j)}/{j + 1})" for j in p["averages"]])
            leading = (
                " * ".join(f"(({i}-{_real(beta)})/{j})" for i, j in enumerate(p["averages"])) or "1"
            )
            self.facts(
                [
                    f"{ratio} {'≠' if 'CUT' in rejected else '='} {_real(scale)}",
                    f"{_real(beta)}-{delta} {'≠' if 'ORDER' in rejected else '='} {_real(alpha)}",
                    f"{leading} = {_real(p['leading'])}",
                    f"{_real(p['leading'])} ≠ 0",
                    f"{factors} = {moment}",
                    ("¬ " if "SLOPE" in rejected else "")
                    + f"({_real(lo)} ≤ {moment} ∧ {moment} ≤ {_real(hi)})",
                ]
            )
        poly = result["polynomial"]
        if not poly.get("coefficients"):
            return
        coeff = list(map(Q, poly["coefficients"]))
        expanded = _sum(f"{_real(v)}*x^{i}" for i, v in enumerate(coeff) if v)
        form = _sum(f"{_real(c)}*x^{a}*(1-x)^{b}" for a, b, c in poly["parts"])
        self.claim(
            f"∀ x : ℝ, 0 ≤ x → x ≤ 1 → ({expanded} = {form} ∧ 0 ≤ {form})",
            "intro x hx hu\n  have h := sub_nonneg.mpr hu\n  constructor\n  · ring\n  · positivity",
        )
        facts = []
        for j, moment in enumerate(poly["moments"]):
            expr = _sum(f"{_real(v)}/{i + j + 1}" for i, v in enumerate(coeff) if v)
            facts.append(f"{_real(scale)}^{j} * ({expr}) = {_real(moment)}")
        self.facts(
            [
                *facts,
                f"{_real(lo)} ≤ {_real(poly['moments'][1])}",
                f"{_real(poly['moments'][1])} ≤ {_real(hi)}",
            ]
        )
        cert = poly.get("previous")
        if not cert or "nodes" not in cert:
            return
        a, b = poly["vanishing"]

        def moment(k):
            return Q(factorial(k + a) * factorial(b), factorial(k + a + b + 1))

        m = Q(cert["bound"])
        lower = cert["kind"] == "LOWER"
        facts = [f"{_real(scale * m)} {'>' if lower else '<'} {_real(hi if lower else lo)}"]
        for i in range(cert["degree"] - a - b + 1):
            value = moment(i + 1) - m * moment(i)
            expr = _sum(f"{_real(w)}*{_real(u)}^{i}" for u, w in cert["nodes"])
            facts.append(f"{expr} = {_real(value if lower else -value)}")
        self.facts(facts)
        if (a, b, scale, m, poly["degree"], lower) == (1, 0, 1, Q(23, 65), 4, True):
            self.claim(
                "∀ a b c m : ℝ, ∀ K : ℝ → ℝ, (∀ v, K v = a*v+b*v^2+c*v^3) →\n"
                "  (∀ v ∈ Set.Icc (0:ℝ) 1, 0 ≤ K v) → Continuation.UnitMass K 1 →\n"
                f"  Continuation.UnitMass (fun v => v*K v) m → m ≤ {_real(hi)} → False",
                "intro a b c m K h p n k e\n  exact (not_lt_of_ge ((Continuation.cubic K h p n k).trans e)) (by norm_num)",
            )
            t = 2 * (Q(poly["moments"][1]) - Q(1, 3))
            if 0 < t <= 1:
                self.claim(
                    f"Continuation.UnitMass (Continuation.density {_real(t)}) 1 ∧\n"
                    f"  Continuation.UnitMass (fun v => v * Continuation.density {_real(t)} v) {_real(poly['moments'][1])}",
                    f"have h := Continuation.quartic (t := {_real(t)}) (by constructor <;> norm_num)\n"
                    "  refine ⟨h.2.2.2.1, ?_⟩\n"
                    f"  rw [show {_real(poly['moments'][1])} = 1/3+{_real(t)}/2 by norm_num]\n"
                    "  exact h.2.2.2.2",
                )
