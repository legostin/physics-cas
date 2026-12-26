"""One common kinetic projection for every body and source. Exact affine cuts in z."""

from dataclasses import dataclass
from fractions import Fraction as Q

from .coherence_fit import span
from .contrast import dot
from .origin_models import check


@dataclass(frozen=True)
class Curve:
    a: Q
    b: Q

    def cuts(self, key, lo, hi):
        return (
            Cut(key + ".lo", lo * self.b - self.a, -lo),
            Cut(key + ".hi", self.a - hi * self.b, hi),
        )

    def value(self, z):
        check(1 + self.b * z > 0)
        return self.a * z / (1 + self.b * z)

    def image(self, window):
        if not self.a:
            return span([0, 0], [True, True])
        ends, closed = [], []
        for edge in (window.left, window.right):
            z = edge.value
            if 1 + self.b * z == 0:
                check(edge.strict)
                y = None
            else:
                y = self.value(z)
            ends.append(y)
            closed.append(not edge.strict)
        if self.a < 0:
            ends.reverse()
            closed.reverse()
        return span(ends, closed)


@dataclass(frozen=True)
class Cut:
    name: str
    coefficient: Q
    rhs: Q
    strict: bool = False

    def accepts(self, z):
        return self.coefficient * z < self.rhs if self.strict else self.coefficient * z <= self.rhs

    @property
    def value(self):
        return self.rhs / self.coefficient


@dataclass
class Window:
    left: Cut
    right: Cut
    impossible: Cut | None = None

    def add(self, row):
        a = row.coefficient
        if not a:
            if not row.accepts(Q(0)):
                self.impossible = row
        elif a > 0:
            if (row.value, not row.strict) < (self.right.value, not self.right.strict):
                self.right = row
        elif (row.value, row.strict) > (self.left.value, self.left.strict):
            self.left = row

    @property
    def empty(self):
        a, b = self.left.value, self.right.value
        return (
            self.impossible is not None
            or a > b
            or (a == b and (self.left.strict or self.right.strict))
        )

    def endpoints(self):
        return span(
            [self.left.value, self.right.value], [not self.left.strict, not self.right.strict]
        )

    def active(self):
        return [self.impossible.name] if self.impossible else [self.left.name, self.right.name]


@dataclass(frozen=True)
class Trial:
    model: object
    charges: dict
    curves: dict
    domain: tuple

    def fit(self, bands):
        tests = tuple(
            row for k, (lo, hi) in bands.items() for row in self.curves[k].cuts(k, lo, hi)
        )
        cuts = self.domain + tests
        w = Window(*cuts[:2])
        for row in cuts[2:]:
            w.add(row)
        return w, cuts

    def signature(self, keys):
        # Curves as rational functions. Positivity conditions are separate.
        return tuple((self.curves[k].a, self.curves[k].b if self.curves[k].a else 0) for k in keys)

    def describe(self, p, bands, proof):
        w, cuts = self.fit(bands)
        row = {
            "geometry": self.model.describe(p.sectors),
            "derivatives": {k: str(dot(v, self.model.axis)) for k, v in p.slopes.items()},
            "masses": {k: str(v) for k, v in self.charges.items()},
            "curves": {k: [str(c.a), str(c.b)] for k, c in self.curves.items()},
            "active": w.active(),
            "unit_failures": [c.name for c in cuts[2:] if not c.accepts(Q(1))],
        }
        if w.empty:
            row["status"] = "excluded"
        else:
            z = (w.left.value + w.right.value) / 2
            check(all(r.accepts(z) for r in cuts))
            signals = {k: c.value(z) for k, c in self.curves.items()}
            check(all(a <= signals[k] <= b for k, (a, b) in bands.items()))
            row.update(
                status="retained",
                overlap=w.endpoints(),
                witness={"z": str(z), "signals": {k: str(x) for k, x in signals.items()}},
                predictions={k: self.curves[k].image(w) for k in p.targets},
            )
        if proof:
            proof.record(self, w, cuts, row)
        return row


def compile_trial(p, g):
    charges = {k: dot(v, g.axis) for k, v in p.bodies.items()}
    curves = {k: Curve(*r.coefficients(g, charges)) for k, r in p.tests.items()}
    domain = [Cut("overlap.lo", Q(-1), -p.overlap[0]), Cut("overlap.hi", Q(1), p.overlap[1])]
    positive = sorted(
        set(p.attractive) | {(r.source, k) for r in p.tests.values() for k in r.positive}
    )
    for s, k in positive:
        b = Q(4, g.norm) * charges[s] * charges[k]
        domain.append(Cut(f"positive.{s}.{k}", -b, Q(1), True))
    return Trial(g, charges, curves, tuple(domain))
