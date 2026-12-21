"""Minimax experimental design with a bounded absolute error and no priors."""

from dataclasses import dataclass

from .bands import (
    ZERO,
    Band,
    Region,
    Unbounded,
    dot,
    scale,
    unit,
    variable_error_bounds,
)


@dataclass(frozen=True)
class Width:
    name: str
    region: Region
    objective: tuple
    maximum: object
    readout: object

    def describe(self):
        if isinstance(self.maximum, Unbounded):
            return {"worst_width": None, "direction": list(map(str, self.maximum.direction))}
        edge = self.maximum
        n = self.region.size // 2
        return {
            "worst_width": str(edge.value),
            "readout": str(self.readout),
            "points": [list(map(str, edge.point[:n])), list(map(str, edge.point[n:]))],
            "weights": {str(i): str(w) for i, w in enumerate(edge.weights) if w},
        }


def worst_case(region, target, probe):
    """Two admissible parameters can explain one future readout iff their
    predictions differ by at most twice the assumed absolute error."""
    n = region.size
    zeros = (0,) * n
    bands = [Band(b.row + zeros, b.lo, b.hi) for b in region.bands]
    bands.extend(Band(zeros + b.row, b.lo, b.hi) for b in region.bands)
    row = probe.row + scale(probe.row, -1)
    bands.append(Band(row, -2 * probe.tolerance, 2 * probe.tolerance))
    pair = Region(2 * n, bands)
    objective = unit(n, target) + scale(unit(n, target), -1)
    result = pair.project(objective)
    if isinstance(result, Unbounded):
        return Width(probe.name, pair, objective, result, None)
    edge = result.hi
    a, b = edge.point[:n], edge.point[n:]
    estimates = [probe.offset + dot(probe.row, p) for p in (a, b)]
    readout = sum(estimates) / 2
    if any(abs(y - readout) > probe.tolerance for y in estimates):
        raise ArithmeticError("Пара моделей не допускает общего результата измерения")
    return Width(probe.name, pair, objective, edge, readout)


def plan(target, lib, region):
    if target not in lib.names or not lib.probes:
        raise ValueError("Для target укажите коэффициент библиотеки и будущие измерения")
    j = lib.names.index(target)
    prior = region.project(unit(region.size, j))
    cases = [worst_case(region, j, p) for p in lib.probes]
    finite = [c.maximum.value for c in cases if not isinstance(c.maximum, Unbounded)]
    best = [
        c.name
        for c in cases
        if not isinstance(c.maximum, Unbounded) and c.maximum.value == min(finite)
    ]
    return cases, {
        "target": target,
        "initial_width": None
        if isinstance(prior, Unbounded)
        else str(prior.hi.value - prior.lo.value),
        "best_finite": best,
        "common_error_frontier": frontier(cases, lib.probes),
        "probes": {c.name: c.describe() for c in cases},
    }


def frontier(cases, probes):
    """Lower envelope of all affine width bounds for a common future error."""
    lines = {}
    for case, probe in zip(cases, probes, strict=True):
        faces = list(variable_error_bounds(case.region, case.objective))
        if isinstance(case.maximum, Unbounded):
            if faces:
                raise ArithmeticError("Ожидалась неограниченная ширина")
            continue
        if not faces or min(m * probe.tolerance + b for m, b in faces) != case.maximum.value:
            raise ArithmeticError("Граница не совпала с прямым расчётом")
        for m, b in faces:
            if m not in lines or b < lines[m][0]:
                lines[m] = (b, [case.name])
            elif b == lines[m][0]:
                lines[m][1].append(case.name)

    # Slopes decrease along the lower envelope. Retain a line touching
    # the envelope at just one point to report ties at a switch.
    hull = []
    for slope, (intercept, names) in sorted(lines.items(), reverse=True):
        at = ZERO
        while hull:
            start, m, b, _ = hull[-1]
            at = (intercept - b) / (m - slope)
            if at >= start:
                break
            hull.pop()
        hull.append((at if hull else ZERO, slope, intercept, names))
    result = []
    for i, (start, m, b, names) in enumerate(hull):
        stop = hull[i + 1][0] if i + 1 < len(hull) else None
        if start == stop:
            continue
        ties = sorted(
            {
                name
                for slope, (intercept, labels) in lines.items()
                if slope * start + intercept == m * start + b
                for name in labels
            }
        )
        result.append(
            {
                "from": str(start),
                "to": None if stop is None else str(stop),
                "slope": str(m),
                "intercept": str(b),
                "best_inside": sorted(set(names)),
                "best_at_start": ties,
            }
        )
    return result
