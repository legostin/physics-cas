"""Find all minimum-cost exceptions to a rational system of weight equations."""

from dataclasses import dataclass
from fractions import Fraction as Q

from sympy import Matrix

from .casimir_shells import check
from .contrast import dot
from .repair_fit import eliminate, interval, pack, unpack


@dataclass(frozen=True)
class Equation:
    name: str
    row: tuple[Q, ...]
    residual: Q
    price: int
    width: Q = Q(0)


def clash(rows, keep, axes):
    """Return an exact combination 0 = 1, or None for a consistent subsystem."""
    idx = sorted(keep, key=lambda i: (bool(rows[i].price), -rows[i].price, i))
    w, point = eliminate([rows[i] for i in idx], axes)
    if w is None:
        check(point is not None)
        return None
    w = {idx[i]: c for i, c in w.items()}
    v = interval(rows, w)[0]
    return {i: c / v for i, c in w.items()}


def fill(names, rows, omitted, readings):
    """An entire affine family. Free coordinates form an identity submatrix."""
    n = len(names)
    kept = [(*r.row, r.residual) for j, r in enumerate(rows) if j not in omitted]
    a, pivots = Matrix(kept or [[0] * (n + 1)]).rref()
    check(n not in pivots)
    free = [j for j in range(n) if j not in pivots]
    point = [Q(0)] * n
    basis = [[Q(int(j == k)) for j in range(n)] for k in free]
    for i, j in enumerate(pivots):
        point[j] = Q(a[i, n])
        for k, v in zip(free, basis, strict=True):
            v[j] = -Q(a[i, k])
    errors = [dot(r.row, point) - r.residual for r in rows]
    check({j for j, v in enumerate(errors) if v} == omitted)
    # A violated equality cannot vary along an optimal family. If it did,
    # some parameter value would restore it without breaking a retained row.
    check(all(not dot(r.row, v) for v in basis for r in rows))
    return {
        "omitted": sorted(omitted),
        "offsets": {rows[j].name: str(errors[j]) for j in sorted(omitted)},
        "point": list(map(str, point)),
        "free": [names[j] for j in free],
        "basis": [list(map(str, v)) for v in basis],
        "readings": {
            name: {"at": str(dot(row, point)), "slopes": [str(dot(row, v)) for v in basis]}
            for name, row in readings.items()
        },
    }


def alternatives(rows, w):
    return sorted((i for i in w if rows[i].price), key=lambda i: (rows[i].price, i))


def search(names, rows, readings):
    axes = tuple(range(len(names)))
    full = frozenset(range(len(rows)))
    best = sum(r.price for r in rows) + 1
    optimal, visited, clashes = set(), set(), {}
    pending = [(frozenset(), 0)]
    while pending:
        omitted, cost = pending.pop()
        if cost > best or omitted in visited:
            continue
        visited.add(omitted)
        w = clash(rows, full - omitted, axes)
        if w is None:
            if cost < best:
                optimal.clear()
                best = cost
            optimal.add(omitted)
            continue
        options = alternatives(rows, w)
        if not options:
            return {"status": "impossible", "conflicts": [pack(w)], "families": [], "cost": None}
        clashes.setdefault(tuple(options), pack(w))
        for i in reversed(options):
            if cost + rows[i].price <= best:
                pending.append((omitted | {i}, cost + rows[i].price))
    check(optimal)
    masks = sorted(optimal, key=lambda m: tuple(sorted(m)))
    return {
        "status": "broken" if best else "exact",
        "cost": best,
        "families": [fill(names, rows, m, readings) for m in masks],
        "conflicts": list(clashes.values()),
    }


def verify(names, rows, readings, result):
    """Prove coverage using just the supplied cuts, without solving again."""
    check(result.keys() == {"status", "cost", "conflicts", "families"})
    witnesses = result["conflicts"]
    check(isinstance(witnesses, list) and len(witnesses) <= 2 ** len([r for r in rows if r.price]))
    cuts = []
    for proof in witnesses:
        w = unpack(proof, len(rows))
        check(interval(rows, w) == (Q(1), Q(0)))
        check(all(sum(c * rows[i].row[j] for i, c in w.items()) == 0 for j in range(len(names))))
        cuts.append(frozenset(alternatives(rows, w)))
    check(len(set(cuts)) == len(cuts))
    best, families = result["cost"], result["families"]
    if best is None:
        check(result["status"] == "impossible" and cuts == [frozenset()] and families == [])
        return
    check(type(best) is int and best >= 0 and result["status"] == ("broken" if best else "exact"))
    check(isinstance(families, list) and families and all(cuts))
    expected = set()
    for fam in families:
        check(isinstance(fam, dict) and isinstance(fam.get("omitted"), list))
        omitted = frozenset(fam["omitted"])
        check(all(type(i) is int and 0 <= i < len(rows) and rows[i].price for i in omitted))
        check(omitted not in expected and sum(rows[i].price for i in omitted) == best)
        check(fill(names, rows, omitted, readings) == fam)
        expected.add(omitted)
    # Each feasible assignment must hit every cut. At cost at most best,
    # hitting all cuts must already identify a listed optimal mask.
    seen, leaves = set(), set()
    pending = [frozenset()]
    while pending:
        omitted = pending.pop()
        if omitted in seen or sum(rows[i].price for i in omitted) > best:
            continue
        seen.add(omitted)
        cut = next((c for c in cuts if c.isdisjoint(omitted)), None)
        if cut is None:
            check(omitted in expected, "Не подтверждена минимальность или полнота списка")
            leaves.add(omitted)
        else:
            pending.extend(omitted | {i} for i in cut)
    check(leaves == expected, "Неполное доказательство")
