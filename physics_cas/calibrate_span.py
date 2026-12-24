"""Global error over arbitrary centers. Each lifted difference is realizable exactly."""

from fractions import Fraction as Q

import sympy as sp

from .bands import Band
from .calibrate_fit import decode
from .calibrate_models import check
from .coherence_design import bound
from .contrast import dot
from .latent_fit import strings
from .responses import Reading, primitive


def realize(p, v, proof):
    """A moment-curve point avoids the finite union of driver hyperplanes."""
    a = v[: p.n]
    for j in range(1, 2 + (p.n - 1) * len(p.drivers)):
        u = tuple(Q(j**i) for i in range(p.n))
        if all(dot(d, u) for d in p.drivers.values()):
            break
    else:
        raise ArithmeticError("Не найдено общее направление")
    t = max(
        (
            (abs(dot(d, a)) + abs(v[p.n + i])) / abs(dot(d, u))
            for i, d in enumerate(p.drivers.values())
        ),
        default=Q(0),
    )
    center = tuple(x * t for x in u) + (Q(0),) * len(p.drivers)
    pair = []
    for s in (1, -1):
        point = tuple(x + s * y for x, y in zip(center, v, strict=True))
        item = decode(p, point)
        if proof:
            proof.products(p, point, item)
        pair.append(item)
    return {"center": strings(center[: p.n]), "worlds": pair}


def lifted(p, k):
    r = (p.table.observations | p.table.probes | p.table.targets)[k]
    return Reading(k, r.source, Band(tuple(map(sp.Rational, p.rows[k])), r.band.lo, r.band.hi))


def uniform(p, plan, proof):
    """Prior bounds and empirical centers are omitted in this separate experiment."""
    local = [lifted(p, k) for k in (*p.observed, *plan)]
    result = {}
    for target in p.table.targets:
        sol = bound(lifted(p, target), local, proof)
        v = tuple(map(Q, sol.get("extreme", sol.get("blind"))))
        result[target] = sol | realize(p, v, proof)
    return result


def shifts(p, proof):
    """Null vectors that keep the value of every calibration driver fixed."""
    rows = [p.rows[k] for k in (*p.observed, *p.table.probes)]
    drivers = [v + (Q(0),) * len(p.drivers) for v in p.drivers.values()]
    mat = sp.Matrix(rows + drivers) if rows or drivers else sp.zeros(0, p.size)
    modes = []
    for x in mat.nullspace():
        v = tuple(map(Q, primitive(x)))
        change = {k: str(dot(p.rows[k], v)) for k in p.table.targets}
        check(all(dot(a, v) == 0 for a in rows + drivers))
        if proof:
            proof.feasible([(a, Q(0)) for a in rows + drivers], v)
            proof.feasible([(tuple(-x for x in a), Q(0)) for a in rows + drivers], v)
        modes.append(
            {"parameters": strings(v[: p.n]), "products": strings(v[p.n :]), "targets": change}
        )
    return modes


def recover(p, plan, proof):
    """Best observable combination with a prescribed nominal response.

    First minimize the worst error on the zero-calibration slice. Applying
    those same weights to the actual rows discovers the extra product terms
    in the observable. The nominal lower bound still applies to that observable.
    """
    data = p.table.observations | p.table.probes
    local = [data[k] for k in (*p.observed, *plan)]
    result = {}
    for k, r in p.table.targets.items():
        fit = bound(r, local, proof)
        if "blind" in fit:
            result[k] = fit
            continue
        weights = {key: Q(w) for key, w in fit["weights"].items()}
        row = tuple(
            sum((w * p.rows[key][i] for key, w in weights.items()), Q(0)) for i in range(p.size)
        )
        check(row[: p.n] == p.rows[k][: p.n])
        if proof:
            proof.combination(p, weights, row)
        result[k] = fit | {
            "products": {name: str(row[p.n + i]) for i, name in enumerate(p.drivers)},
            "matches": row == p.rows[k],
        }
    return result
