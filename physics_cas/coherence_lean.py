"""Ring identities for the learned tests, ambiguous worlds and rational projection certificates."""

from fractions import Fraction as Q

from . import coherence
from .campaign_lean import Certificates
from .synthesis_lean import _real

LEMMAS = tuple(
    "Coherence." + s
    for s in ("perspective", "perturb", "infer", "mix", "triangle", "two_worlds", "composition")
) + ("Campaign.error",)


def reading(row, x, g):
    inner = " + ".join(f"{_real(Q(a))} * {z}" for a, z in zip(row.band.row, x, strict=True) if a)
    return f"({g} * ({inner or '(0 : ℝ)'}))"


class Proof(Certificates):
    def identity(self, design, item):
        x = [f"x{i}" for i in range(design.n)]
        gains = {s: f"g{i}" for i, s in enumerate(design.sources)}

        def value(k):
            row = design.rows[k]
            return reading(row, x, gains[row.source])

        lhs = " + ".join(" * ".join([_real(Q(w)), *map(value, keys)]) for w, keys in item["terms"])
        binders = " ".join([*x, *gains.values()])
        fact = f"∀ {binders} : ℝ, {lhs} = 0"
        if fact not in self.checked:
            self.checked.add(fact)
            self.claim(fact, f"intro {binders}\n  ring")

    def invisible(self, design, keys, direction):
        for k in keys:
            expr = reading(design.rows[k], [_real(Q(v)) for v in direction], _real(Q(1)))
            self.number(f"{expr} = 0")

    def worlds(self, design, keys, target, w):
        for k in [*keys, target]:
            row = design.rows[k]
            a = reading(row, [_real(Q(x)) for x in w["base"]], _real(Q(1)))
            b = reading(row, [_real(Q(x)) for x in w["shifted"]], _real(Q(w["gains"][row.source])))
            self.number(f"{a} {'≠' if k == target else '='} {b}")


def certificate(report):
    proof = Proof()
    coherence.audit(report, proof=proof)
    return (
        "-- Identities for arbitrary source strengths, ambiguity witnesses and compiled LP facts.\n"
        "-- Matrix construction, generic ranks, plan search and projection assembly are external.\n"
        "import PhysicsCAS.Coherence\n"
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {name}\n" for name in LEMMAS)
    )
