"""Check selected geometric actions as one-dimensional sections of rational inequalities."""

from fractions import Fraction as Q

from . import origin
from .campaign_lean import Certificates
from .synthesis_lean import _real

LEMMAS = tuple(
    "OriginLaw." + s
    for s in (
        "kinetic",
        "ratio",
        "band",
        "monotone",
        "gap",
        "envelope",
        "obstruction",
        "common",
        "full",
        "suppressed",
    )
)


def test(row, z):
    symbol = "<" if row.strict else "≤"
    return f"{_real(row.coefficient)} * {z} {symbol} {_real(row.rhs)}"


class Proof(Certificates):
    def implied(self, rows, goal):
        fact = "∀ z : ℝ, " + " → ".join([*(test(row, "z") for row in rows), goal])
        if fact not in self.checked:
            self.checked.add(fact)
            names = " ".join(f"h{i}" for i in range(len(rows)))
            self.claim(fact, "intro z " + names + "\n  linarith")

    def record(self, trial, w, cuts, rec):
        g = trial.model
        self.number(f"0 < {_real(g.norm)}")
        self.number(f"{_real(g.norm)} = 2 * {_real(g.n)} + {_real(g.axis[0])} ^ 2")
        if w.empty:
            self.implied([w.impossible] if w.impossible else [w.left, w.right], "False")
            return
        for i, face in enumerate((w.left, w.right)):
            x = _real(face.value)
            op = "<" if face.strict else "≤"
            self.implied([face], f"{x} {op} z" if i == 0 else f"z {op} {x}")
            if not face.strict:
                for rule in cuts:
                    self.number(test(rule, x))
        z = _real(Q(rec["witness"]["z"]))
        for rule in cuts:
            self.number(test(rule, z))
        for k, v in rec["predictions"].items():
            c = trial.curves[k]
            a, b = _real(c.a), _real(c.b)
            for j, edge in enumerate((w.left, w.right)):
                t = _real(edge.value)
                upper = 1 + c.b * edge.value
                y = v["ends"][1 - j if c.a < 0 else j]
                if not upper:
                    self.number(f"1 + {b}*{t} = 0")
                else:
                    self.number(f"0 < 1 + {b}*{t}")
                    self.number(f"{a}*{t} = {_real(Q(y))} * (1+{b}*{t})")


def certificate(result):
    proof = Proof()
    origin.audit(result, proof=proof)
    return (
        "-- Cuts, extrema and witnesses for the models listed in examples.\n"
        "-- Action grammar, coverage, input calibration and interpretation are external.\n"
        "import PhysicsCAS.Origin\n"
        + proof.finish().split("import PhysicsCAS.Relations\n", 1)[1]
        + "".join(f"#print axioms {name}\n" for name in LEMMAS)
    )
