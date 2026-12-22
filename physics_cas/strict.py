"""Exact projections with strict faces, open ends, rays and nonattainment proofs."""

from dataclasses import dataclass

import sympy as sp

from .bands import ONE, ZERO, Band, Region, scale, unit
from .synthesis import sparse, vector
from .synthesis_lean import _linear, _real


@dataclass(frozen=True)
class Edge:
    value: object  # None for infinity
    included: bool

    def describe(self):
        return {"value": None if self.value is None else str(self.value), "included": self.included}


@dataclass(frozen=True)
class Segment:
    lower: Edge
    upper: Edge

    def describe(self):
        return {"lower": self.lower.describe(), "upper": self.upper.describe()}


def merge(segments):
    """Union on the line, retaining unattainable isolated points as gaps."""

    def key(edge):
        return (edge.value is not None, edge.value or ZERO, not edge.included)

    result = []
    for s in sorted(segments, key=lambda s: key(s.lower)):
        if not result:
            result.append(s)
            continue
        prev = result[-1]
        a, b = prev.upper, s.lower
        if a.value is None:
            continue
        if b.value is not None and (
            a.value < b.value or (a.value == b.value and not a.included and not b.included)
        ):
            result.append(s)
        elif (
            s.upper.value is None
            or a.value < s.upper.value
            or (a.value == s.upper.value and s.upper.included)
        ):
            result[-1] = Segment(prev.lower, s.upper)
    return result


def _witness(region, objective, proof):
    """Positive common slack, or a certificate that no slack is possible."""
    if proof:
        proof.use(region)
    if region.point is None:
        if proof:
            proof.upper((ZERO,) * region.size, -ONE, region.contradiction)
        return None, {"contradiction": sparse(region.contradiction)}
    point = region.point
    if not point[-1]:
        edge = region.project(objective).hi
        point = edge.point
        if not edge.value:
            if proof:
                proof.upper(objective, ZERO, edge.weights)
            return None, {"zero_margin": sparse(edge.weights)}
    if point[-1] <= 0:
        raise ArithmeticError("Нет положительного запаса")
    if proof:
        values = ", ".join(map(_real, point))
        proof.claim(
            f"∃ {proof.z} : ℝ, {proof.assumption} ∧ 0 < z{region.size - 1}",
            f"refine ⟨{values}, ?_⟩\n  norm_num [{proof.domain}]",
        )
    return point, {"point": vector(point)}


class StrictRegion:
    """Last coordinate is a shared slack 0 < s ≤ 1 for the strict rows.

    Once a positive witness exists the closed lift is exactly the closure:
    taking convex combinations with the witness approaches every boundary point.
    """

    def __init__(self, size, bands=(), cuts=(), strict=(), proof=None):
        self.proof = proof
        self.size = size
        self.slack = unit(size + 1, size)
        padded = [Band(b.row + (ZERO,), b.lo, b.hi) for b in bands]
        padded.append(Band(self.slack, ZERO, ONE))
        faces = [((*row, ZERO), rhs) for row, rhs in cuts]
        faces.extend(((*row, ONE), rhs) for row, rhs in strict)
        self.region = Region(size + 1, padded, cuts=faces)
        self.point, self.report = _witness(self.region, self.slack, proof)

    def _ray(self, row):
        # A recession vector has zero last component, retaining positive slack.
        ray = Region(
            self.size + 1, [Band(row, ONE, ONE)], cuts=[(h.row, ZERO) for h in self.region.rows]
        )
        if ray.point is None or ray.point[-1]:
            raise ArithmeticError("Не удалось восстановить неограниченный луч")
        if self.proof:
            self.proof.feasible(ray)
        return {"ray": vector(ray.point)}

    def project(self, objective):
        if self.point is None:
            raise ValueError("Нельзя проецировать пустую область")
        row = tuple(objective) + (ZERO,)
        edges = self.region.finite_edges(row)
        report = {}
        ends = []
        for sign, label in ((-1, "lower"), (1, "upper")):
            target = scale(row, sign)
            if sign not in edges:
                ends.append(Edge(None, False))
                report[label] = self._ray(target)
                continue
            e = edges[sign]
            if self.proof:
                self.proof.use(self.region)
                self.proof.upper(target, sign * e.value, e.weights, e.point)
            record = {"closure": vector(e.point), "weights": sparse(e.weights)}
            included = True
            if not e.point[-1]:
                face = Region(
                    self.size + 1,
                    [Band(row, e.value, e.value)],
                    cuts=[(h.row, h.rhs) for h in self.region.rows],
                )
                witness, test = _witness(face, self.slack, self.proof)
                included = witness is not None
                record["face"] = test
            elif self.proof:
                # The closure witness has positive slack, checked at that value.
                values = ", ".join(map(_real, e.point))
                self.proof.claim(
                    f"∃ {self.proof.z} : ℝ, {self.proof.assumption} ∧ 0 < z{self.size} ∧ {_linear(row)} = {_real(e.value)}",
                    f"refine ⟨{values}, ?_⟩\n  norm_num [{self.proof.domain}]",
                )
            ends.append(Edge(e.value, included))
            report[label] = record
        seg = Segment(*ends)
        return seg, {"range": seg.describe(), "certificates": report}


def _value(edge, lower):
    if edge.value is not None:
        return edge.value
    return -sp.oo if lower else sp.oo


def _segment(lo, hi):
    a, b = _value(lo, True), _value(hi, False)
    if a < b or a == b and lo.included and hi.included:
        return Segment(lo, hi)
    return None


def _max_edge(e, f, lower):
    a, b = _value(e, lower), _value(f, lower)
    if a == b:
        return Edge(e.value, e.included and f.included)
    return e if (a > b) == lower else f


def clip(segments, low, high):
    """Restrict a union to a closed window."""
    if low > high:
        raise ValueError("Перепутаны границы окна")
    parts = []
    for s in segments:
        l = _max_edge(s.lower, Edge(low, True), True)
        h = _max_edge(s.upper, Edge(high, True), False)
        if part := _segment(l, h):
            parts.append(part)
    return merge(parts)


def subtract(segments, removed):
    """Exact set difference of unions of possibly open segments."""
    result = merge(segments)
    for x in merge(removed):
        new = []
        for s in result:
            if x.lower.value is not None:
                edge = _max_edge(s.upper, Edge(x.lower.value, not x.lower.included), False)
                if part := _segment(s.lower, edge):
                    new.append(part)
            if x.upper.value is not None:
                edge = _max_edge(s.lower, Edge(x.upper.value, not x.upper.included), True)
                if part := _segment(edge, s.upper):
                    new.append(part)
        result = new
    return result


def expand(segments, amount):
    """Minkowski sum with a symmetric closed error band."""
    if amount < 0:
        raise ValueError("Отрицательный допуск")

    def moved(e, d):
        return e if e.value is None else Edge(e.value + d, e.included)

    return merge(Segment(moved(s.lower, -amount), moved(s.upper, amount)) for s in segments)
