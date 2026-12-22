"""Synthesize positive scalar modes from two sources with known material charges.

For effective (scaled) couplings d and universal term g, one mode contributes
p_s = d (g + Q_s·d). Both the source and test charges use the same d.
"""

from dataclasses import dataclass

import sympy as sp

from .bands import ONE, ZERO, Band, dot, scale, unit
from .expressions import Expressions
from .responses import check_responses, primitive
from .strict import StrictRegion, merge
from .synthesis import vector


def difference(a, b):
    return tuple(x - y for x, y in zip(a, b, strict=True))


def invisible(charges, groups, proof):
    """Joint shifts of a coupling vector and universal term that preserve
    both source strengths and all measured sensitivities, for any mode.
    """
    a, b = charges
    rows = [r.band.row for group in groups.values() for r in group]
    matrix = sp.Matrix([*rows, difference(charges[b], charges[a])])
    shifts = []
    for v in matrix.nullspace():
        direction = primitive(v)
        offset = -dot(charges[a], direction)
        proof.shift(rows, charges, direction, offset)
        shifts.append({"axis": vector(direction), "universal": str(offset)})
    return shifts


def sources(raw, channels, groups, materials):
    if len(groups) != 2 or not isinstance(raw, dict) or set(raw) != set(groups):
        raise ValueError("Для composition нужны составы ровно двух наблюдаемых источников")
    return read_charges(raw, channels, groups, materials)


def read_charges(raw, channels, groups, materials):
    charges = {}
    for s in groups:
        if isinstance(raw[s], str) and raw[s] in materials:
            charges[s] = materials[raw[s]]
            continue
        if not isinstance(raw[s], dict) or set(raw[s]) != set(channels):
            raise ValueError("Задайте чувствительность источника по каждому каналу")
        charges[s] = Expressions(()).vector([raw[s][c] for c in channels])
    return charges


@dataclass(frozen=True)
class Mode:
    # The actual couplings are (axis, universal) / sqrt(denominator).
    axis: tuple
    universal: object
    denominator: object

    def signal(self, charge):
        return scale(self.axis, (self.universal + dot(self.axis, charge)) / self.denominator)

    def describe(self):
        return {
            "axis": vector(self.axis),
            "universal": str(self.universal),
            "denominator": str(self.denominator),
        }


def synthesize(charges, points):
    """Exact Gram factorization for two sources, or None if no positive model exists."""
    a, b = charges
    h = difference(charges[b], charges[a])
    delta = difference(points[b], points[a])
    change = dot(h, delta)
    if change < 0 or (not change and (any(delta) or dot(h, points[a]))):
        return None
    modes = []
    rest = points[a]
    if change:
        first = Mode(delta, dot(h, points[a]) - dot(charges[a], delta), change)
        modes.append(first)
        rest = difference(points[a], first.signal(charges[a]))
    if any(rest):
        modes.append(Mode(rest, ONE - dot(charges[a], rest), ONE))
    for s, q in charges.items():
        p = points[s]
        total = tuple(sum((m.signal(q)[j] for m in modes), ZERO) for j in range(len(q)))
        if total != p:
            raise ArithmeticError("Ошибка восстановления отклика из найденных связей")
    return modes


@dataclass(frozen=True)
class Case:
    name: str
    region: StrictRegion

    # p_target occupies the first n slots, except when exactly zero.
    def responses(self, n, point):
        p = point[:n]
        if self.name == "multiple":
            return p, point[n : 2 * n]
        if self.name == "same":
            return p, p
        if self.name == "zero_target":
            return (ZERO,) * n, p
        if self.name == "zero_other":
            return p, (ZERO,) * n
        return p, scale(p, (-ONE if self.name == "opposite" else ONE) / point[n])

    def objective(self, row):
        if self.name == "zero_target":
            return (ZERO,) * self.region.size
        return row + (ZERO,) * (self.region.size - len(row))


def _allows_zero(readings):
    return all(r.band.lo <= 0 <= r.band.hi for r in readings)


def branches(target, other, h, proof):
    """Exact positive-mode cases. h = Q_target - Q_other.

    With two nonzero collinear responses write p_other = ±p_target / t.
    The sign of h·(p_target-p_other) then reduces to linear comparisons.
    """
    n = len(h)
    a, b = [[r.band for r in group] for group in (target, other)]
    zero = (ZERO,) * n
    yield Case("same", StrictRegion(n, [*a, *b, Band(h, 0, 0)], proof=proof))
    if _allows_zero(other):
        yield Case("zero_other", StrictRegion(n, a, strict=[(scale(h, -1), 0)], proof=proof))
    if _allows_zero(target):
        yield Case("zero_target", StrictRegion(n, b, strict=[(h, 0)], proof=proof))
    t = unit(n + 1, n)
    u = h + (ZERO,)
    padded = [Band(k.row + (ZERO,), k.lo, k.hi) for k in a]
    for name, sign, strict in (
        ("larger", 1, [(scale(t, -1), -1), (scale(u, -1), 0)]),
        ("smaller", 1, [(scale(t, -1), 0), (t, 1), (u, 0)]),
        ("opposite", -1, [(scale(t, -1), 0), (scale(u, -1), 0)]),
    ):
        cuts = []
        for k in b:
            cuts.extend([(scale(k.row, -sign) + (k.lo,), 0), (scale(k.row, sign) + (-k.hi,), 0)])
        yield Case(name, StrictRegion(n + 1, padded, cuts, strict, proof))
    pairs = [Band(k.row + zero, k.lo, k.hi) for k in a]
    pairs.extend(Band(zero + k.row, k.lo, k.hi) for k in b)
    yield Case("multiple", StrictRegion(2 * n, pairs, strict=[(scale(h, -1) + h, 0)], proof=proof))


def witness(case, point, charges, groups, target, proof=None):
    other = next(s for s in groups if s != target)
    p, q = case.responses(len(charges[target]), point)
    points = {target: p, other: q}
    check_responses(groups, points)
    modes = synthesize(charges, points)
    if modes is None or len(modes) > 1 and case.name != "multiple":
        raise ArithmeticError("Свидетель не удовлетворяет закону состава")
    if proof:
        proof.modes(charges, points, modes, groups)
    return {
        "responses": {s: vector(points[s]) for s in groups},
        "modes": [mode.describe() for mode in modes],
    }


def analyze(charges, groups, proof=None, request=None):
    target = request.source if request else next(iter(groups))
    other = next(s for s in groups if s != target)
    h = difference(charges[target], charges[other])
    result = {"target": target, "contrast": vector(h), "cases": {}}
    if request is None and all(_allows_zero(rs) for rs in groups.values()):
        # The exact minimum is already realized. Do not pretend to exclude
        # additional nonzero fits.
        points = {s: (ZERO,) * len(h) for s in groups}
        if proof:
            proof.modes(charges, points, [], groups)
        return {
            **result,
            "minimum": 0,
            "solution": {"responses": {s: vector(x) for s, x in points.items()}, "modes": []},
        }
    fits = []
    single = []
    many = []
    for case in branches(groups[target], groups[other], h, proof):
        name = case.name
        region = case.region
        record = region.report.copy()
        result["cases"][name] = record
        if region.point is None:
            continue
        model = witness(case, region.point, charges, groups, target)
        record["model"] = model
        fits.append((len(model["modes"]), name, case))
        if request is None:
            # The zero solution has already been tested. No smaller
            # nonzero count is possible after a successful single mode.
            if len(model["modes"]) == 1:
                break
            continue
        row = case.objective(request.band.row)
        segment, bounds = region.project(row)
        record.update(bounds)
        for label, edge in (("lower", segment.lower), ("upper", segment.upper)):
            if edge.included:
                cert = bounds["certificates"][label]
                end = cert["face"]["point"] if "face" in cert else cert["closure"]
                ep = tuple(map(sp.Rational, end))
                cert["model"] = witness(case, ep, charges, groups, target)
                if dot(row, ep[:-1]) != edge.value:
                    raise ArithmeticError("Несовпадение края прогноза")
        if name != "multiple":
            single.append(segment)
        if name in ("same", "multiple"):
            many.append(segment)
    if request is not None:
        result["single"] = [s.describe() for s in merge(single)]
        result["any"] = [s.describe() for s in merge(many)]
    elif fits:
        count, name, case = min(fits)
        result["minimum"] = count
        result["solution"] = witness(case, case.region.point, charges, groups, target, proof)
    else:
        result["minimum"] = None
    return result
