"""Projective search for a single shared vector of matter couplings.

On a simplex of rays, polarize each quadratic form. Dropping the requirement
that the products come from one point gives an outer linear problem. Only a
one-ray inner problem can supply physical witnesses.
"""

from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from math import isqrt

from .cone import maximize
from .contrast import Limit, dot


@dataclass
class Problem:
    dimension: int
    # Each (i,j) column stores bounds on the symmetric bilinear entries
    # of all homogeneous inequalities, before the normalization equality.
    scalar: dict
    vector: tuple
    nuisance: dict
    labels: list


def roots(n):
    """The global sign is immaterial. Boundary rays may occur in two cells."""
    for signs in product((1, -1), repeat=n - 1):
        yield tuple(
            tuple(F(s if i == j else 0) for i in range(n)) for j, s in enumerate((1, *signs))
        )


def split(vertices):
    i, j = max(
        combinations(range(len(vertices)), 2),
        key=lambda ij: sum(
            (a - b) ** 2 for a, b in zip(vertices[ij[0]], vertices[ij[1]], strict=True)
        ),
    )
    middle = tuple((x + y) / 2 for x, y in zip(vertices[i], vertices[j], strict=True))
    return tuple(tuple(middle if k == u else v for k, v in enumerate(vertices)) for u in (i, j))


def sparse(values):
    return {str(i): str(v) for i, v in enumerate(values) if v}


def combine(basis, x, y):
    """Endpoints for xᵀ M y. Enclose mixed entries before relaxing rank."""
    size = len(basis[0, 0])
    lo, hi = [F(0)] * size, [F(0)] * size
    for (i, j), column in basis.items():
        w = x[i] * y[j] + (x[j] * y[i] if i != j else 0)
        if w:
            for k, (a, b) in enumerate(column):
                lo[k] += w * (a if w > 0 else b)
                hi[k] += w * (b if w > 0 else a)
    return tuple(zip(lo, hi, strict=True))


def master(problem, vertices, inner, entry=None, bridge=False):
    """Maximize or minimize W on the slice sum x_i² = 1."""
    if inner and len(vertices) != (2 if bridge else 1):
        raise ValueError("Для построения модели выберите одно направление")
    end = int(inner)

    def col(v):
        return [a[end] for a in v]

    columns = []
    names = []
    pairs = [(0, 1)] if bridge else combinations_with_replacement(range(len(vertices)), 2)
    for i, j in pairs:
        x, y = vertices[i], vertices[j]
        coeff = entry(x, y) if entry else combine(problem.scalar, x, y)
        length = dot(x, y)
        columns.append([*col(coeff), length, -length])
        names.append(f"{i},{j}")
    names.append("vector")
    columns.append([*col(problem.vector), 0, 0])
    for key, values in problem.nuisance.items():
        columns.append([*values, 0, 0])
        names.append(key)
    rhs = [0] * len(problem.labels) + [1, -1]
    return names, columns, rhs


def _first_square(lo, hi, den):
    x = lo * den
    w = isqrt(x.numerator // x.denominator)
    if w * w < x:
        w += 1
    return w if w * w <= hi * den else None


def fixed_constraints(problem, coefficients):
    """Scale out the integer direction. Only calibration variables remain."""
    a, b, w = coefficients
    terms = combine(problem.scalar, (F(a), F(b)), (F(a), F(b)))
    return tuple(-(x[1] + w * w * y[1]) for x, y in zip(terms, problem.vector, strict=True))


def interior(problem, integer):
    """Find short rational nuisance parameters strictly inside the bands."""
    a, b, w = integer["coefficients"]
    den = a * a + b * b
    names = list(problem.nuisance)
    rhs = fixed_constraints(problem, (a, b, w))
    cols = list(problem.nuisance.values())
    old = integer["witness"]
    chosen = [den * F(old.get(k, 0)) for k in names]
    try:
        result = maximize([*cols, [1] * len(rhs)], rhs, [0] * len(cols) + [1])
    except Limit:
        result = None
    if result and result.feasible and result.value > 0:
        for decimals in range(16):
            values = [round(x, decimals) for x in result.x[:-1]]
            if any(
                not x
                for k, x in zip(names, values, strict=True)
                if k == "inverse" or k.startswith("gain")
            ):
                continue
            if all(
                dot(values, row) < bnd
                for row, bnd in zip(zip(*cols, strict=True), rhs, strict=True)
            ):
                chosen = values
                break
    if not all(
        dot(chosen, row) <= bnd for row, bnd in zip(zip(*cols, strict=True), rhs, strict=True)
    ):
        raise ArithmeticError("Не подтверждены целые коэффициенты")
    return {k: str(x) for k, x in zip(names, chosen, strict=True) if x}


def _integers(cells, limit, optimize):
    """Order two-operator hypotheses by |a|+|b|, including nonprimitive pairs."""
    if not limit:
        return None
    skipped = []
    for total in range(1, limit + 1):
        candidates = set()
        for vertices, record in cells.values():
            if record["status"] == "EXCLUDED":
                continue
            start, end = sorted(vertices)
            # For these two-dimensional sign charts, a/total determines the ray.
            sign = 1 if start[1] > 0 else -1
            for a in range(-(-start[0] * total // 1), end[0] * total // 1 + 1):
                b = (total - a) * sign
                den = a * a + b * b
                if (
                    record["status"] == "BOUNDED"
                    and _first_square(F(record["lower"]["value"]), F(record["upper"]["value"]), den)
                    is None
                ):
                    continue
                candidates.add((a, b))
        for a, b in sorted(candidates):
            if len(skipped) >= 24:
                return {"status": "INCOMPLETE", "checked": skipped}
            den = a * a + b * b
            ray = ((F(a), F(b)),)
            outer = optimize(ray, False)
            if outer["status"] == "EXCLUDED" or (
                outer["status"] == "BOUNDED"
                and _first_square(F(outer["lower"]["value"]), F(outer["upper"]["value"]), den)
                is None
            ):
                skipped.append({"pair": [a, b], "outer": outer})
                continue
            inner = optimize(ray, True)
            if inner["status"] != "BOUNDED":
                return {"status": "INCOMPLETE", "checked": skipped}
            l, h = inner["lower"], inner["upper"]
            lo, hi = F(l["value"]), F(h["value"])
            w = _first_square(lo, hi, den)
            if w is None:
                return {"status": "INCOMPLETE", "checked": skipped}
            share = (F(w * w, den) - lo) / (hi - lo) if hi > lo else F(0)
            x, y = l["witness"], h["witness"]
            witness = {
                k: str((1 - share) * F(x.get(k, 0)) + share * F(y.get(k, 0)))
                for k in sorted(x.keys() | y.keys())
            }
            return {
                "status": "MINIMUM",
                "coefficients": [a, b, w],
                "checked": skipped,
                "height": total,
                "witness": witness,
            }
    return {"status": "EXCLUDED", "checked": skipped}


def solve(problem, tolerance, splits, integer_limit=0):
    if integer_limit and problem.dimension != 2:
        raise ValueError("Для целочисленного поиска нужны два оператора")

    @lru_cache(maxsize=2048)
    def entry(x, y):
        return combine(problem.scalar, x, y)

    slices = {}

    def optimize(vertices, inner, bridge=False):
        names, cols, rhs = master(problem, vertices, inner, entry, bridge)
        bounds = []
        for sign in (-1, 1):
            try:
                sol = maximize(cols, rhs, [sign * int(k == "vector") for k in names])
            except Limit:
                return {"status": "UNRESOLVED"}
            if not sol.feasible:
                return {"status": "EXCLUDED", "dual": sparse(sol.prices)}
            if inner and any(
                not z
                for k, z in zip(names, sol.x, strict=True)
                if k == "inverse" or k.startswith("gain")
            ):
                return {"status": "UNRESOLVED"}
            bounds.append(
                {
                    "value": str(sign * sol.value),
                    **(
                        {"witness": {k: str(z) for k, z in zip(names, sol.x, strict=True) if z}}
                        if inner
                        else {"dual": sparse(sol.prices)}
                    ),
                }
            )
        return {"status": "BOUNDED", "lower": bounds[0], "upper": bounds[1]}

    cells = {}

    def visit(path, vertices):
        record = optimize(vertices, False)
        cells[path] = (vertices, record)
        if record["status"] == "EXCLUDED":
            return
        for v in vertices:
            if v not in slices:
                trial = optimize((v,), True)
                slices[v] = trial if trial["status"] == "BOUNDED" else None

    for j, vertices in enumerate(roots(problem.dimension)):
        visit(str(j), vertices)
    count = 0
    while True:
        available = [t for t in slices.values() if t]
        outer = [(path, t) for path, (_, t) in cells.items() if t["status"] != "EXCLUDED"]
        if not outer:
            break
        lo = hi = None
        if available:
            lo = min(F(t["lower"]["value"]) for t in available)
            hi = max(F(t["upper"]["value"]) for t in available)

        def priority(pair, lo=lo, hi=hi):
            path, t = pair
            if t["status"] == "UNRESOLVED":
                return (2, -len(path))
            if lo is None:
                return (1, -len(path))
            return (0, max(lo - F(t["lower"]["value"]), F(t["upper"]["value"]) - hi))

        path, worst = max(outer, key=priority)
        level, gap = priority((path, worst))
        if (not level and gap <= tolerance) or count >= splits or problem.dimension == 1:
            break
        vertices, _ = cells.pop(path)
        for j, child in enumerate(split(vertices)):
            visit(path + "." + str(j), child)
        count += 1

    result = {
        "splits": count,
        "leaves": {p: t for p, (_, t) in cells.items()},
        "slices": [{"ray": list(map(str, v)), **z} for v, z in slices.items() if z],
    }
    if not outer:
        if available:
            raise ArithmeticError("Противоречие между оценками")
        return {**result, "status": "EXCLUDED"}
    if all(t["status"] == "BOUNDED" for _, t in outer):
        low = min(F(t["lower"]["value"]) for _, t in outer)
        high = max(F(t["upper"]["value"]) for _, t in outer)
        result["outer"] = [str(low), str(high)]
        if available and (low > lo or high < hi):
            raise ArithmeticError("Внешняя оценка не содержит модель")
    if integer_limit:
        result["integer"] = _integers(cells, integer_limit, optimize)
        if result["integer"]["status"] == "MINIMUM":
            result["integer"]["fit"] = interior(problem, result["integer"])
    if not available and result.get("integer", {}).get("status") == "MINIMUM":
        integer = result["integer"]
        a, b, _ = integer["coefficients"]
        solution = integer["witness"]
        bound = {"value": solution.get("vector", "0"), "witness": solution}
        trial = {"ray": [str(a), str(b)], "lower": bound, "upper": bound, "status": "BOUNDED"}
        available = [trial]
        lo = hi = F(bound["value"])
        result["slices"].append(trial)
    if not available:
        return {**result, "status": "UNRESOLVED"}
    # For one fixed ray the two endpoint models interpolate in homogeneous
    # variables. Merge overlapping intervals without filling genuine holes.
    cover = []
    intervals = [(F(t["lower"]["value"]), F(t["upper"]["value"])) for t in available]
    # A mixed column can interpolate the two physical endpoints. For
    # barycentric (p,q), take nuisance variables with weights proportional
    # to p²|x|², 2pq x·y, q²|y|². The scalar then has rank one throughout.
    if problem.dimension == 2:
        result["bridges"] = {}
        for path, (vertices, _) in cells.items():
            x, y = vertices
            if not (slices[x] and slices[y] and dot(x, y) > 0):
                continue
            bridge = optimize(vertices, True, True)
            if bridge["status"] == "BOUNDED":
                result["bridges"][path] = bridge["lower"]["witness"]
                intervals.append(
                    (
                        min(F(slices[v]["lower"]["value"]) for v in vertices),
                        max(F(slices[v]["upper"]["value"]) for v in vertices),
                    )
                )
    for a, b in sorted(intervals):
        if cover and a <= cover[-1][1]:
            cover[-1][1] = max(b, cover[-1][1])
        else:
            cover.append([a, b])
    precise = "outer" in result and lo - low <= tolerance and high - hi <= tolerance
    return {
        **result,
        "inner": [list(map(str, v)) for v in cover],
        "status": "BRACKETED" if precise else "WITNESS",
    }
