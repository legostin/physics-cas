"""Worst-case experimental design with independent errors and shared additive offsets."""

from dataclasses import dataclass
from functools import cache
from itertools import combinations

import sympy as sp


@dataclass(frozen=True)
class Probe:
    name: str
    scene: str
    channel: str
    at: object
    error: object
    group: str
    cost: int


@dataclass(frozen=True)
class Span:
    """Lower and upper constraints. An empty inner range is allowed."""

    lo: object
    hi: object

    @property
    def empty(self):
        return self.lo > self.hi

    def intersect(self, b):
        return Span(max(self.lo, b.lo), min(self.hi, b.hi))

    def shift(self, x):
        return Span(self.lo + x, self.hi + x)

    def minus(self, b):
        return Span(self.lo - b.hi, self.hi - b.lo)

    def pad(self, x):
        return Span(self.lo - x, self.hi + x)

    def mid(self):
        if self.empty:
            raise ArithmeticError("Пустое пересечение")
        return (self.lo + self.hi) * sp.Rational(1, 2)

    def report(self):
        return [str(self.lo), str(self.hi)]


@dataclass(frozen=True)
class Window:
    source: str
    span: Span
    rate: object


@dataclass(frozen=True)
class Conflict:
    probes: tuple
    group: str
    lower: Window
    upper: Window

    @property
    def gap(self):
        return self.lower.span.lo - self.upper.span.hi

    @property
    def rate(self):
        return self.lower.rate + self.upper.rate

    @property
    def threshold(self):
        return self.gap / self.rate if self.rate else sp.oo

    def report(self):
        return {
            "probes": list(self.probes),
            "group": self.group,
            "lower_from": self.lower.source,
            "upper_from": self.upper.source,
            "lower": str(self.lower.span.lo - self.lower.rate),
            "upper": str(self.upper.span.hi + self.upper.rate),
            "margin": str(self.gap - self.rate),
        }


def raw(prediction, inner):
    return Span(prediction.hi, prediction.lo) if inner else prediction


def conditional(predictions, probes, observed, biases, inner):
    bounds = dict(biases)
    for key, y in observed.items():
        p = probes[key]
        reading = raw(predictions[key], inner).pad(p.error)
        allowed = Span(y, y).minus(reading)
        bounds[p.group] = bounds[p.group].intersect(allowed)
    return bounds


def feasible(offsets):
    return all(not v.empty for v in offsets.values())


@dataclass(frozen=True)
class Comparison:
    alternatives: tuple
    threshold: object
    witness: object

    def at(self, names):
        return max(
            (w for w in self.alternatives if names.issuperset(w.probes)),
            key=lambda w: w.threshold,
            default=None,
        )


def collision(offsets_a, offsets_b, groups, signals):
    """Construct one shared readout vector and fixed offsets explaining it."""
    left, right = {}, {}
    for group, rows in groups.items():
        bounds = rows[0].span
        for win in rows[1:]:
            bounds = bounds.intersect(win.span.pad(win.rate))
        delta = bounds.mid()
        a = offsets_a[group].intersect(offsets_b[group].shift(-delta)).mid()
        left[group] = a
        right[group] = a + delta
    readings = {}
    for name, (p, u, v) in signals.items():
        common = u.shift(left[p.group]).intersect(v.shift(right[p.group]))
        readings[name] = str(common.mid())
    return {
        "readings": readings,
        "offsets": [{k: str(v) for k, v in x.items()} for x in (left, right)],
    }


def compare_pair(a, b, offsets_a, offsets_b, future, inner):
    """Two interval forecasts can agree only if one common offset difference works.

    A disjoint pair of bounds on this difference is a witness using at most two
    probes. The threshold multiplies all *future* independent error bounds.
    """
    if not feasible(offsets_a) or not feasible(offsets_b):
        # Inner feasibility of past data was not established. Such a pair
        # supplies no necessary constraint on the cost of a future plan.
        return Comparison((), sp.oo, None)
    groups = {k: [Window("", offsets_b[k].minus(v), sp.S.Zero)] for k, v in offsets_a.items()}
    threshold = sp.S.Zero
    alternatives = {}
    signals = {}

    def test(group, u, v):
        nonlocal threshold
        conflict = Conflict(tuple(sorted({u.source, v.source} - {""})), group, u, v)
        if conflict.gap <= 0:
            return
        threshold = max(threshold, conflict.threshold)
        if conflict.gap > conflict.rate:
            old = alternatives.get(conflict.probes)
            if old is None or old.threshold < conflict.threshold:
                alternatives[conflict.probes] = conflict

    for p in future:
        u, v = raw(a[p.name], inner), raw(b[p.name], inner)
        groups[p.group].append(Window(p.name, u.minus(v), 2 * p.error))
        signals[p.name] = (p, u.pad(p.error), v.pad(p.error))
        if inner:
            # A nonempty difference range alone does not ensure that both
            # original readout ranges are nonempty.
            for span in (u, v):
                w = Window(p.name, span, p.error)
                test(p.group, w, w)
    for group, rows in groups.items():
        for u in rows:
            for v in rows:
                test(group, u, v)
    witness = None
    if not alternatives and inner:
        witness = collision(offsets_a, offsets_b, groups, signals)
    return Comparison(tuple(alternatives.values()), threshold, witness)


def minimum(comparisons, costs):
    """Minimize total cost over every subset satisfying the disjunctions of witnesses."""
    if any(not c.alternatives for c in comparisons):
        return None
    requirements = sorted(comparisons, key=lambda x: len(x.alternatives))

    @cache
    def search(indices):
        selected = frozenset(indices)
        limit = sp.oo
        for req in requirements:
            current = req.at(selected)
            if current is None:
                return min(
                    search(tuple(sorted(selected.union(w.probes)))) for w in req.alternatives
                )
            limit = min(limit, current.threshold)
        return (sum(costs[i] for i in indices), -limit, len(indices), indices)

    cost, negative, _, names = search(())
    return {"probes": list(names), "cost": cost, "scale": str(-negative)}


def design(predictions, probes, biases, observed):
    outer = {
        key: conditional(values, probes, observed, biases, False)
        for key, values in predictions.items()
    }
    inner = {
        key: conditional(values, probes, observed, biases, True)
        for key, values in predictions.items()
    }
    survivors = [name for name in sorted(outer) if feasible(outer[name])]
    guaranteed = [name for name in survivors if feasible(inner[name])]
    future = [probes[key] for key in sorted(probes) if key not in observed]
    costs = {p.name: p.cost for p in future}
    pairs = list(combinations(survivors, 2))
    possible = []
    necessary = []
    records = []
    for i, j in pairs:
        left, right = predictions[i], predictions[j]
        hi = compare_pair(left, right, outer[i], outer[j], future, False)
        lo = compare_pair(left, right, inner[i], inner[j], future, True)
        possible.append(hi)
        if feasible(inner[i]) and feasible(inner[j]):
            necessary.append(lo)
        records.append(
            {
                "models": [i, j],
                "status": "SEPARATED"
                if hi.alternatives
                else "OVERLAP"
                if lo.witness
                else "UNRESOLVED",
                "all_probes_scale": [str(hi.threshold), str(lo.threshold)],
                "common_outcome": lo.witness,
            }
        )
    plan = minimum(possible, costs) if pairs else None
    lower = minimum(necessary, costs) if pairs else None
    if plan:
        for record, c in zip(records, possible, strict=True):
            record["separation"] = c.at(frozenset(plan["probes"])).report()
    if not survivors:
        status = "REJECTED"
    elif len(survivors) == 1:
        status = "RETAINED" if guaranteed else "UNRESOLVED"
    elif plan:
        status = "PLANNED"
    elif any(r["status"] == "OVERLAP" for r in records):
        status = "OVERLAP"
    else:
        status = "UNRESOLVED"
    return {
        "status": status,
        "survivors": survivors,
        "confirmed_compatible": guaranteed,
        "offsets": {k: {g: v.report() for g, v in spans.items()} for k, spans in outer.items()},
        "pairs": records,
        "plan": plan,
        "cost_floor": None if lower is None else lower["cost"],
        "optimal_cost": bool(plan and lower and plan["cost"] == lower["cost"]),
    }
