"""Exact certificates for the compiled scalar inequalities and observable combinations."""

from fractions import Fraction as Q

from . import calibrate
from .campaign_lean import Certificates
from .contrast import dot
from .synthesis_lean import _real

LEMMAS = tuple(
    "Calibrate." + s
    for s in ("product", "offset", "overlap", "lower", "upper", "mass", "compensation")
) + ("Campaign.error",)


class Proof(Certificates):
    def products(self, p, point, item):
        for i, (k, d) in enumerate(p.drivers.items()):
            t = Q(item["calibration"][k])
            self.number(f"|{_real(t)}| ≤ 1")
            self.number(f"{_real(point[p.n + i])} = {_real(t)} * {_real(dot(d, point[: p.n]))}")

    def combination(self, p, weights, row):
        for i, x in enumerate(row):
            terms = [
                f"{_real(w)} * {_real(p.rows[k][i])}" for k, w in weights.items() if p.rows[k][i]
            ]
            self.number((" + ".join(terms) or "(0 : ℝ)") + f" = {_real(x)}")


def certificate(report):
    proof = Proof()
    calibrate.audit(report, proof=proof)
    return (
        "-- Compiled calibration cones, feasible points, bounds and reconstruction weights.\n"
        "-- Model compilation, completeness of enumeration and assembly of results are external.\n"
        "import PhysicsCAS.Calibrate\n"
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {name}\n" for name in LEMMAS)
    )
