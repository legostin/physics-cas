"""Lean checks of the compiled inequalities, polynomial cuts and witnesses."""

from fractions import Fraction as Q
from math import comb

from .probe_lean import ProbeProof
from .relation_fit import compile_problem
from .synthesis_lean import _real


def _sum(terms):
    return " + ".join(terms) or "(0 : ℝ)"


class RelationProof(ProbeProof):
    def upper(self, rows, goal, weights, target):
        faces = []
        prices = []
        for i, w in weights.items():
            sign = 1 if w > 0 else -1
            r = rows[i]
            faces.append((tuple(sign * x for x in r.row), r.width + sign * r.residual))
            prices.append(abs(w))
        self.bound(faces, goal, target, prices)

    def finish(self):
        if not self.claims:
            raise ValueError("Нет завершённых проверок")
        src = super().finish()

        # A balanced conjunction avoids elaboration depth growing linearly
        # in the number of certified segments.
        def join(lo, hi):
            if hi - lo == 1:
                return f"claim{lo}", f"check{lo}"
            mid = (lo + hi) // 2
            a, b = join(lo, mid)
            c, d = join(mid, hi)
            return f"({a} ∧ {c})", f"⟨{b}, {d}⟩"

        stmt, proof = join(0, len(self.claims))
        src = src.split("theorem constraints :", 1)[0] + (
            f"theorem constraints : {stmt} :=\n  {proof}\n\nend Generated\n#print axioms Generated.constraints\n"
        )
        return (
            "-- Scale laws on two unknown curves. Matrix assembly, coverage and\n"
            "-- translation of observations into polynomials are external.\n"
            "import PhysicsCAS.Relations\n" + src.split("import PhysicsCAS.Probes\n", 1)[1]
        )

    def _section(self, item):
        a, b = map(Q, item["at"])
        poly = list(map(Q, item["power"]))
        n = len(poly) - 1
        lhs = _sum(f"{_real(c)} * x^{i}" for i, c in enumerate(poly) if c)
        ctrl = _sum(
            f"{_real(c * comb(n, i))} * s^{i} * t^{n - i}"
            for i, c in enumerate(map(Q, item["controls"]))
            if c
        )
        goal = f"∀ x : ℝ, {_real(a)} ≤ x → x ≤ {_real(b)} → 0 ≤ {lhs}"
        if goal not in self.checked:
            self.checked.add(goal)
            if not n:
                self.claim(goal, "intro x h k\n  norm_num")
                return
            self.claim(
                goal,
                f"intro x h k\n  refine ScaleLaw.segment {n} (by norm_num) "
                f"(fun s t => {ctrl}) ?_ ?_ h k\n"
                "  · intro s t hs ht\n    positivity\n  · ring",
            )

    def record(self, result, laws, readings, questions):
        if result["status"] == "SECANT":
            self.secant(result, laws[0])
            return
        if result["status"] == "ANALYTIC":
            self.analytic(result, laws[0], readings, questions)
            return
        blocks, faces, _ = compile_problem(laws, readings, questions)
        if result["status"] == "UNRESOLVED":
            return
        if result["status"] == "EXCLUDED":
            prices = [Q(0)] * len(faces)
            for i, w in result["dual"]:
                prices[i] = Q(w)
            functional = tuple(map(Q, result["functional"]))
            bound = Q(result["upper"])
            self.bound(faces, functional, bound, prices)
            facts = [f"{_real(bound)} < 0"]
            for p in result["proofs"]:
                for piece in p["sections"]:
                    self._section(piece)
                facts += [f"0 ≤ {_real(a)}" for a in [p["constant"], *p["profile"]]]
            if "rule" in result:
                rule = result["rule"]
                facts.append(f"{_real(rule['second_max'])} < {_real(rule['first_min'])}")
            self.claim(" ∧\n  ".join(facts), "norm_num")
            return
        # Each witness is a nonnegative combination of compiled columns.
        point = []
        facts = []
        for block, m in zip(blocks, result["models"], strict=True):
            basis = [(block.column("curve", None), Q(m["constant"]))]
            basis.extend((block.column("curve", Q(h)), Q(w)) for h, w in m["hinges"])
            basis.extend((block.column("profile", i), Q(w)) for i, w in enumerate(m["profile"]))
            for _, w in basis:
                if w:
                    facts.append(f"0 ≤ {_real(w)}")
            predicted = [Q(1), *map(Q, m["predictions"]), *map(Q, m["profile"])]
            point.extend(predicted)
            for i, y in enumerate(predicted):
                expr = _sum(f"{_real(v[i])} * {_real(w)}" for v, w in basis if v[i] and w)
                facts.append(f"{expr} = {_real(y)}")
        for row, rhs in faces:
            expr = _sum(
                f"{_real(c)} * {_real(v)}" for c, v in zip(row, point, strict=True) if c and v
            )
            facts.append(f"{expr} ≤ {_real(rhs)}")
        for i in range(0, len(facts), 12):
            self.claim(" ∧\n  ".join(facts[i : i + 12]), "norm_num")

    def analytic(self, result, law, readings, template):
        for i, (y, row) in enumerate(zip(result["predictions"], readings, strict=True)):
            x = row.observation.x
            k = result["template"]
            offset = row.offsets[k] if row.offsets else Q(0)
            s = 1 if row.observation.target else law.scale
            weights = [1] if row.observation.target else law.inverse()

            def term(u, p, x=x, s=s):
                if x is None:
                    return f"({p}*{_real(u)}/{_real(s)})"
                return f"(1/(1+{_real(x)}*{_real(u)}/{_real(s)}))^{p}"

            expr = _sum(
                f"{_real(w)}*{_real(c)}*{term(u, p)}"
                for w, u in template
                for p, c in enumerate(weights, 1)
                if c
            )
            accepted = (
                f"{_real(row.low)} ≤ {_real(y)} - {_real(offset)} ∧ "
                f"{_real(y)} - {_real(offset)} ≤ {_real(row.high)}"
            )
            if i in result["failed"]:
                accepted = f"¬ ({accepted})"
            self.claim(f"{expr} = {_real(y)} ∧ ({accepted})", "norm_num")

    def secant(self, result, law):
        a, b = result["interval"]
        m = result["mean_floor"]
        factor = law.moment(1)
        facts = [
            f"0 < {_real(a)}",
            f"{_real(a)} < {_real(b)}",
            f"max {_real(a)} ({_real(factor)}*{_real(result['slope_floor'])}) = {_real(m)}",
            f"{_real(b)} {'<' if result['slope_excluded'] else '≥'} {_real(m)}",
        ]
        for t in result["tests"]:
            c = Q(t["x"]) / law.scale
            alpha, beta, y = map(_real, (t["alpha"], t["beta"], t["minimum"]))
            eqs = [f"0 < {beta}"]
            for u in (a, b):
                pole = _sum(
                    f"{_real(w)}*(1/(1+{_real(c)}*{_real(u)}))^{p}"
                    for p, w in enumerate(law.inverse(), 1)
                    if w
                )
                eqs.append(f"{pole} = {alpha} - {beta} * {_real(u)}")
            eqs.extend(
                [
                    f"{alpha} - {beta} * {_real(m)} = {_real(t['upper'])}",
                    f"{_real(t['upper'])} {'<' if t['excluded'] else '≥'} {y}",
                    f"{alpha} - {beta} * {_real(factor)} * {_real(t['slope_cap'])} = {y}",
                ]
            )
            goal = " ∧\n  ".join(facts + eqs)
            if goal not in self.checked:
                self.checked.add(goal)
                self.claim(goal, "norm_num [max_def]")
