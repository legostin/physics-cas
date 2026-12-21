"""Enumerate irreducible compatible supports and design separating experiments."""

from dataclasses import dataclass
from itertools import combinations

import sympy as sp

from .bands import Band, Interval, Region, Unbounded, dot, unit
from .decision import plan
from .identities import Flow, Unresolved
from .library import compile_library

FORMAT = "physics-cas/synthesis/1"


def restrict(values, indices):
    return tuple(values[i] for i in indices)


def extend(values, indices, size):
    indexed = dict(zip(indices, values, strict=True))
    return tuple(indexed.get(i, sp.S.Zero) for i in range(size))


def vector(values):
    return list(map(str, values))


def sparse(weights):
    return {str(i): str(v) for i, v in enumerate(weights) if v}


def limits(interval, offset=0):
    if isinstance(interval, Unbounded):
        return [None, None]
    return [str(edge.value + offset) for edge in (interval.lo, interval.hi)]


def certificate(interval):
    if isinstance(interval, Unbounded):
        return {"direction": vector(interval.direction)}
    return {
        name: {"point": vector(edge.point), "weights": sparse(edge.weights)}
        for name, edge in (("lower", interval.lo), ("upper", interval.hi))
    }


@dataclass
class Candidate:
    indices: tuple
    region: Region
    coefficients: tuple
    predictions: tuple

    @property
    def unique(self):
        return all(isinstance(v, Interval) and v.lo.value == v.hi.value for v in self.coefficients)

    def describe(self, lib):
        point = extend(self.region.point, self.indices, len(lib.names))
        rates = lib.rates(point)
        flow = Flow(lib.state, rates) if lib.conserved else None
        if flow and any(not lib.state.zero(flow.derivative(f)) for f in lib.conserved):
            raise ArithmeticError("Модель нарушает исходное тождество")
        return {
            "support": list(restrict(lib.names, self.indices)),
            "identified": self.unique,
            "coefficient_ranges": list(map(limits, self.coefficients)),
            "point": vector(self.region.point),
            "law_at_point": {
                name: str(lib.state.compact(e)) for name, e in zip(lib.outputs, rates, strict=True)
            },
            "predictions": {
                p.name: limits(result, p.offset)
                for p, result in zip(lib.probes, self.predictions, strict=True)
            },
        }


def analyze(lib, indices, region):
    coeffs = tuple(region.project(unit(len(indices), j)) for j in range(len(indices)))
    predictions = tuple(region.project(restrict(p.row, indices)) for p in lib.probes)
    return Candidate(indices, region, coeffs, predictions)


def minimal_models(lib, full):
    """Every feasible support contains a minimal model. Every other support
    violates a necessary condition witnessed by a nonnegative combination."""
    size = len(lib.names)
    models = []
    conflicts = []
    solutions = []
    required = []
    solved = 0
    compatible = 0
    for width in range(size + 1):
        for indices in combinations(range(size), width):
            mask = sum(1 << i for i in indices)
            if any(mask & prev == prev for prev in solutions):
                compatible += 1
                continue
            if any(not mask & need for need in required):
                continue
            solved += 1
            if solved > 4096 or len(models) > 128:
                raise Unresolved("Слишком много конкурирующих моделей")
            if width == size:
                region = full.region
            else:
                region = Region(
                    width, (Band(restrict(b.row, indices), b.lo, b.hi) for b in lib.bands)
                )
            if region.point is not None:
                solutions.append(mask)
                compatible += 1
                models.append(full if width == size else analyze(lib, indices, region))
                continue
            # A nonzero combination a·c <= -1 rules out all supports disjoint
            # from the support of a. Prove the lift to the full library again.
            w = region.contradiction
            row = tuple(dot(w, (h.row[i] for h in full.region.rows)) for i in range(size))
            full.region.check_dual(w, row, -1)
            need = sum(1 << i for i, v in enumerate(row) if v)
            if not need or need & mask:
                raise ArithmeticError("Неверный сертификат исключения")
            required.append(need)
            conflicts.append(
                {
                    "at_least_one": [name for name, v in zip(lib.names, row) if v],
                    "normal": vector(row),
                    "weights": sparse(w),
                }
            )
    return models, {
        "total": 2**size,
        "compatible": compatible,
        "tested": solved,
        "conflicts": conflicts,
    }


def _separates(a, b, tolerance):
    if isinstance(a, Unbounded) or isinstance(b, Unbounded):
        return False
    return a.hi.value + 2 * tolerance < b.lo.value or b.hi.value + 2 * tolerance < a.lo.value


def _cover(masks):
    """Minimum cardinality set cover, ties by the original probe order."""
    paths = {0: ()}
    for j, mask in enumerate(masks):
        if mask:
            for seen, chosen in list(paths.items()):
                together = seen | mask
                option = chosen + (j,)
                old = paths.get(together)
                if old is None or (len(option), option) < (len(old), old):
                    paths[together] = option
            if len(paths) > 65536:
                raise Unresolved("Слишком много комбинаций будущих измерений")
    return paths[max(paths)]  # the bitwise union is reachable and largest


def design(lib, models, full):
    pairs = list(combinations(range(len(models)), 2))
    masks = []
    tests = []
    distinguished = 0
    for j, p in enumerate(lib.probes):
        separated = [
            idx
            for idx, (i, k) in enumerate(pairs)
            if _separates(models[i].predictions[j], models[k].predictions[j], p.tolerance)
        ]
        mask = sum(1 << i for i in separated)
        distinguished |= mask
        masks.append(mask)
        tests.append(
            {
                "name": p.name,
                "row": vector(p.row),
                "offset": str(p.offset),
                "tolerance": str(p.tolerance),
                "pairs_separated": len(separated),
                "adds_rank": isinstance(full.predictions[j], Unbounded),
            }
        )
    # Find a minimum subset removing all removable null directions. Independent
    # rows form a matroid, so greedily adding pivots is sufficient here.
    names = []
    matrix = [list(b.row) for b in lib.bands]
    matrix.extend(list(p.row) for p in lib.probes)
    if matrix:
        pivots = sp.Matrix(matrix).T.rref()[1]
        names = [lib.probes[i - len(lib.bands)].name for i in pivots if i >= len(lib.bands)]
    return {
        "probes": tests,
        "minimum_pair_cover": [lib.probes[j].name for j in _cover(masks)],
        "unseparated_pairs": [
            [i + 1, j + 1] for k, (i, j) in enumerate(pairs) if not distinguished & (1 << k)
        ],
        "independent_probes": names,
        "remaining_unbounded_dimensions": len(full.region.kernel) - len(names),
    }


@dataclass
class Synthesis:
    report: dict
    region: Region | None = None
    full: Candidate | None = None
    widths: tuple = ()


def synthesize(data):
    meta = {"format": FORMAT, "sympy": sp.__version__, "input": data}
    try:
        return _run(data, meta)
    except Unresolved as exc:
        return Synthesis({**meta, "status": "UNRESOLVED", "reason": str(exc)})


def _run(data, meta):
    lib = compile_library(data)
    size = len(lib.names)
    report = {
        **meta,
        "coefficients": list(lib.names),
        "outputs": list(lib.outputs),
        "terms": [vector(lib.state.compact(v) for v in term) for term in lib.terms],
        "nonzero": vector(lib.guards),
        "structural_kernel": list(map(vector, lib.structural_kernel)),
        "bands": [
            {"label": label, "row": vector(b.row), "interval": [str(b.lo), str(b.hi)]}
            for label, b in zip(lib.labels, lib.bands, strict=True)
        ],
    }
    region = Region(size, lib.bands)
    if region.point is None:
        report.update(status="INCONSISTENT", contradiction=sparse(region.contradiction))
        return Synthesis(report, region)
    full = analyze(lib, tuple(range(size)), region)
    models, search = minimal_models(lib, full)
    report.update(
        status="COMPATIBLE",
        full={
            **full.describe(lib),
            "kernel": list(map(vector, region.kernel)),
            "bounds": [certificate(v) for v in full.coefficients],
            "probe_bounds": {p.name: certificate(v) for p, v in zip(lib.probes, full.predictions)},
        },
        supports=search,
        minimal=[m.describe(lib) for m in models],
        design=design(lib, models, full),
    )
    cases = ()
    if "target" in data and lib.probes:
        cases, report["minimax"] = plan(data["target"], lib, region)
    return Synthesis(report, region, full, tuple(cases))
