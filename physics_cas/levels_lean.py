"""Every discovered identity is checked for arbitrary real state coordinates."""

from . import levels
from .campaign_lean import Certificates
from .synthesis_lean import _linear, _real

LEMMAS = tuple(
    "LevelLaw." + s
    for s in ("line", "suppression", "universal", "band", "chart", "compare", "segment")
)


class Proof(Certificates):
    def identity(self, rows, terms):
        # Multiply by all denominators before substitution. No sign assumptions
        # are needed for this polynomial identity.
        args = " ".join(f"z{i}" for i in range(len(rows[0].top)))
        entries = []
        for c, keys in terms:
            product = [_real(c)]
            for i, r in enumerate(rows):
                product.append("(" + _linear(r.top if i in keys else r.bottom) + ")")
            entries.append(" * ".join(product))
        fact = f"∀ {args} : ℝ, " + " +\n    ".join(entries) + " = 0"
        if fact not in self.checked:
            self.checked.add(fact)
            self.claim(fact, f"intro {args}\n  ring")


def certificate(report):
    proof = Proof()
    levels.audit(report, proof=proof)
    return (
        "-- Identities with denominators cleared, dual bounds and explicit points.\n"
        "-- Compiling the model, choosing minors and interpreting measurements are external.\n"
        "import PhysicsCAS.Levels\n"
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {name}\n" for name in LEMMAS)
    )
