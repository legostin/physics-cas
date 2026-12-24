"""Project a homogeneous interval system onto a scalar, with certificates per cone."""

from fractions import Fraction as Q
from itertools import product

from .cone import Unbounded, maximize
from .contrast import dot
from .latent_models import axis, check, matrix
from .repair_fit import pack


def negate(v):
    return tuple(-x for x in v)


def add_eq(rows, v, b):
    rows.extend([(v, b), (negate(v), -b)])


def linear(rows, goal):
    cols = tuple(zip(*(a for a, _ in rows), strict=True))
    b = tuple(y for _, y in rows)
    signs = tuple(negate(col) for col in cols)
    sol = maximize(cols + signs, b, goal + negate(goal))
    prices = pack(dict(enumerate(sol.prices)))
    if not sol.feasible:
        return {"conflict": prices}
    point = tuple(x - y for x, y in zip(sol.x[: len(goal)], sol.x[len(goal) :], strict=True))
    return {"point": list(map(str, point)), "value": str(sol.value), "dual": prices}


def optimum(rows, goal):
    try:
        return linear(rows, goal)
    except Unbounded:
        zero = (Q(0),) * len(goal)
        point = linear(rows, zero)
        rays = [(r, Q(0)) for r, _ in rows]
        rays.append((negate(goal), Q(-1)))
        ray = linear(rays, zero)
        return {"point": point["point"], "ray": ray["point"]}


def directions(p, names):
    # Only coefficients carrying electronic uncertainty need signs.
    extra = [p.n + j for j, k in enumerate(names) if any(e for _, e in p.effects[k])]
    return [*range(p.n), *extra]


def prepare(p, names, mode):
    blocks = matrix(p, names)
    d = p.n + len(names)
    predict = bool(p.missing and mode == "project")
    size = d + int(predict or mode == "radius")
    chart = p.profile or (p.missing[2] if p.missing else None)
    if chart:
        chart = chart + (Q(0),) * (size - p.n)
    if p.anchor:
        chart = axis(size, p.n + names.index(p.anchor))
    objective = (Q(0),) * size
    if predict or mode == "radius":
        objective = axis(size, d)
    elif mode == "project" and p.target in names:
        objective = axis(size, p.n + names.index(p.target))
    mixed = sorted({f for _, noise in blocks for f, _ in noise if sum(map(bool, f)) > 1})
    check(len(mixed) <= 12, "Слишком много направлений связанных ошибок")
    indices = directions(p, names)
    check(len(indices) <= 10)
    return blocks, mixed, chart, objective, indices


def constraints(p, mode, setup, mask, branch, *, completions=None):
    """Unsplit correlated errors use the triangle bound, never an inner approximation."""
    blocks, mixed, chart, objective, indices = setup
    size = len(objective)
    signs = [0] * size
    rows = []
    for j, s in zip(indices, mask, strict=True):
        signs[j] = s
        rows.append((tuple(-s * x for x in axis(size, j)), Q(0)))
    if mode in ("silent", "base"):
        add_eq(rows, tuple(Q(s) if i < p.n else Q(0) for i, s in enumerate(signs)), Q(1))
    if chart is not None:
        add_eq(rows, chart, Q(mode != "silent"))
    if mode == "radius":
        rows.append((negate(objective), Q(0)))
    assigned = dict(zip(mixed, branch))
    for f, s in assigned.items():
        rows.append((tuple(-s * x for x in f) + (Q(0),) * (size - len(f)), Q(0)))
    if completions is not None:
        # In the common normalized chart, each missing raw value contributes
        # a prescribed linear form. All prior sign and chart rows get zeros.
        tail = (Q(0),) * len(completions[p.rows[0].name])
        rows = [(a + tail, b) for a, b in rows]
    for i, (r, (v, noises)) in enumerate(zip(p.rows, blocks, strict=True)):
        width = [Q(0)] * size
        for f, e in noises:
            for j, x in enumerate(f):
                if x:
                    width[j] += e * (assigned[f] * x if f in assigned else signs[j] * abs(x))
        if mode == "radius":
            v = v + (Q(0),)
            width[-1] = abs(p.effects[p.anchor][i][0])
        elif size > len(v):
            v = v + (Q(r.name == p.missing[0]),)
        for s in (-1, 1):
            lhs = tuple(s * x - y for x, y in zip(v, width, strict=True))
            if completions is not None:
                lhs += tuple(s * x for x in completions[r.name])
            rows.append((lhs, Q(0)))
    return rows


def exact(p, setup, x):
    for i, (r, (v, noise)) in enumerate(zip(p.rows, setup[0], strict=True)):
        w = x[: len(v)]
        y = x[-1] if p.missing and len(x) > len(v) and r.name == p.missing[0] else 0
        allowance = abs(p.effects[p.anchor][i][0]) * x[-1] if p.anchor and not p.target else 0
        if abs(dot(w, v) + y) > allowance + sum(e * abs(dot(w, f)) for f, e in noise):
            return False
    return True


def vector(record, key):
    return tuple(map(Q, record[key]))


def group(p, names, mode):
    setup = prepare(p, names, mode)
    _, mixed, chart, goal, indices = setup
    check(mode != "project" or chart is not None)
    leaves = []

    def solve(mask, branch):
        check(len(leaves) < 8192, "Слишком много областей знаков")
        rows = constraints(p, mode, setup, mask, branch)
        info = {"signs": list(mask), "split": list(branch)}
        a = optimum(rows, negate(goal))
        if "conflict" in a:
            leaves.append(info | a)
            return
        b = optimum(rows, goal) if any(goal) and mode != "radius" else a
        # An extremizer of the relaxed program is sharp if it is realizable.
        # A ray needs a fixed sign for every mixture along its whole path.
        accepted = all(
            exact(p, setup, vector(item, "point"))
            and ("ray" not in item or len(branch) == len(mixed))
            for item in (a, b)
        )
        if accepted and mode == "project":
            # A sharp pair of endpoints does not by itself fill the interval.
            # Ensure the segment stays in a single linearity region.
            x, y = vector(a, "point"), vector(b, "point")
            accepted = all(
                dot(f, x[: len(f)]) * dot(f, y[: len(f)]) >= 0 for f in mixed[len(branch) :]
            )
        if not accepted:
            check(len(branch) < len(mixed), "Не восстановлена точная область")
            for s in (-1, 1):
                solve(mask, branch + (s,))
            return
        if mode == "radius":
            leaves.append(info | {"minimum": str(-Q(a["value"])), "bound": a})
        elif mode == "project":
            interval = [
                None if "ray" in item else str(sign * Q(item["value"]))
                for sign, item in ((-1, a), (1, b))
            ]
            leaves.append(info | {"bounds": [a, b], "range": interval})
        else:
            leaves.append(info | {"point": a["point"]})

    # For homogeneous constraints the opposite normal describes the same model.
    for mask in product((-1, 1), repeat=len(indices)):
        if mode in ("base", "silent") and mask[0] < 0:
            continue
        if (
            mode == "project"
            and not p.anchor
            and all(x * s <= 0 for x, s in zip(chart[: p.n], mask[: p.n], strict=True))
        ):
            continue
        solve(mask, ())
        if mode in ("base", "silent") and "point" in leaves[-1]:
            break
    return {"mode": mode, "effects": list(names), "leaves": leaves}


def merge(intervals):
    spans = [
        [Q(a) if a is not None else None, Q(b) if b is not None else None] for a, b in intervals
    ]
    spans.sort(key=lambda z: (z[0] is not None, z[0]))
    result = []
    for a, b in spans:
        if result and (result[-1][1] is None or a is None or result[-1][1] >= a):
            c = result[-1][1]
            result[-1][1] = max(c, b) if b is not None and c is not None else None
        else:
            result.append([a, b])
    return [[None if x is None else str(x) for x in row] for row in result]
