"""Lean certificates for compiled branches, extrema and common readouts."""

from fractions import Fraction as Q

from . import campaign
from .contrast import dot
from .latent_lean import duals
from .relation_lean import RelationProof
from .repair_fit import unpack
from .synthesis_lean import _real

LEMMAS = tuple("Campaign." + s for s in ("completion", "intervals", "error", "separate", "star"))


class Certificates(RelationProof):
    def unique(self, rows, goal, bound, prices):
        used = tuple((row, w) for row, w in zip(rows, prices, strict=True) if w)
        key = (used, goal, bound)
        if key not in self.checked:
            self.checked.add(key)
            self.bound(rows, goal, bound, prices)

    def number(self, fact):
        if fact not in self.checked:
            self.checked.add(fact)
            self.claim(fact, "norm_num")

    def gap(self, a, b, error, t):
        self.number(f"{_real(a)} - {_real(b)} = 2 * {_real(error)} * {_real(t)}")
        if t > 1:
            self.number(f"2 * {_real(error)} < {_real(a)} - {_real(b)}")

    def blind(self, p, group):
        duals(self, p, group)

    def exclusion(self, rows, weights):
        w = unpack(weights, len(rows))
        prices = [w.get(i, Q(0)) for i in range(len(rows))]
        v = dot(prices, [rhs for _, rhs in rows])
        self.unique(rows, (Q(0),) * len(rows[0][0]), v, prices)
        self.number(f"{_real(v)} < 0")

    def feasible(self, rows, point):
        for row, b in rows:
            parts = [f"{_real(a)} * {_real(x)}" for a, x in zip(row, point, strict=True) if a and x]
            self.number((" + ".join(parts) or "(0 : ℝ)") + f" ≤ {_real(b)}")


def certificate(report):
    proof = Certificates()
    campaign.audit(report, proof=proof)
    return (
        "-- Compiled rational systems, separating bounds and feasible points.\n"
        "-- Enumeration, input conversion and the physical model are external.\n"
        "import PhysicsCAS.Campaign\n"
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {name}\n" for name in LEMMAS)
    )
