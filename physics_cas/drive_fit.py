"""Exact minimax fit to unknown waveforms, with the active separating readout."""

from fractions import Fraction as Q

from . import repair_fit as lp
from .cone import maximize
from .contrast import dot
from .drive_models import check


def response(p, moments, d):
    """Rows in time-major order, columns are samples of one shared pulse."""
    n = p.samples
    if d.time is not None:
        return [tuple(Q(j == d.time) for j in range(n))]
    signal = [tuple(dot(d.direction, map(Q, r)) for r in m.tolist()) for m in moments[:n]]
    rows = []
    for i in range(n):
        for c, f in enumerate(p.filters):
            kernel = [
                sum((w * signal[k - j][c] for j, w in enumerate(f) if j <= k), Q(0))
                for k in range(i + 1)
            ]
            rows.append(tuple(reversed(kernel)) + (Q(0),) * (n - 1 - i))
    return rows


def best(base, cols, positive, saved):
    # min ||base + C x||_infty, x_i >= 0 for i in positive.
    # Dual: max w·base, ||w||_1 <= 1, w·C_i >= 0 (zero for free variables).
    n = len(base)
    if saved is None:
        signs = [(j, -1) for j in range(len(cols))] + [
            (j, 1) for j in range(len(cols)) if j not in positive
        ]
        columns = [tuple(sign * cols[j][i] for j, sign in signs) + (Q(1),) for i in range(n)]
        columns += [tuple(-v for v in r[:-1]) + (Q(1),) for r in columns]
        sol = maximize(columns, [Q(0)] * len(signs) + [Q(1)], base + tuple(-v for v in base))
        check(sol.feasible)
        weights = {i: sol.x[i] - sol.x[n + i] for i in range(n) if sol.x[i] != sol.x[n + i]}
        x = [Q(0)] * len(cols)
        for (j, s), v in zip(signs, sol.prices[:-1], strict=True):
            x[j] -= s * v
    else:
        x = list(map(Q, saved["point"]))
        weights = lp.unpack(saved["dual"], n)
    check(len(x) == len(cols) and all(x[j] >= 0 for j in positive))
    check(sum(map(abs, weights.values())) <= 1)

    def cost(row):
        return sum((w * row[i] for i, w in weights.items()), Q(0))

    for j, col in enumerate(cols):
        w = cost(col)
        check(w >= 0 if j in positive else w == 0)
    offset = cost(base)
    residual = [v + dot(x, r) for v, r in zip(base, zip(*cols, strict=True), strict=True)]
    check(max(map(abs, residual)) == offset)
    return {"point": list(map(str, x)), "dual": lp.pack(weights), "distance": str(offset)}


def group(p, devices, blocks, left, right, saved=None):
    # If right is None, fit one model to actual data.
    def columns(name):
        return list(zip(*(row for d in devices for row in blocks[name][d.label]), strict=True))

    a = columns(left)
    if right is None:
        obs = tuple(v for d in devices for v in p.data[d.label])
        base = tuple(p.strength * x - y for x, y in zip(a[0], obs, strict=True))
        cols = a
        positive = {0}
    else:
        b = columns(right)
        base = tuple(p.strength * (x - y) for x, y in zip(a[0], b[0], strict=True))
        cols = a + [tuple(-x for x in col) for col in b]
        positive = {0, p.samples}
    answer = best(base, cols, positive, saved)
    x = list(map(Q, answer["point"]))
    for j in positive:
        x[j] += p.strength
    w = lp.unpack(answer["dual"], len(base))
    # Compact labels also fix the order of the raw measurements.
    keys = [f"{d.label}[{i}]" for d in devices for i in range(len(blocks[left][d.label]))]
    answer["weights"] = {keys[i]: str(v) for i, v in w.items()}
    answer["pulses"] = {left: list(map(str, x[: p.samples]))}
    if right is not None:
        answer["pulses"][right] = list(map(str, x[p.samples :]))
        lhs = dot(a[0], tuple(w.get(i, Q(0)) for i in range(len(base)))) * p.strength
        rhs = dot(b[0], tuple(w.get(i, Q(0)) for i in range(len(base)))) * p.strength
        check(lhs - rhs == Q(answer["distance"]))
        answer["contrast"] = {"left_min": str(lhs), "right_max": str(rhs)}
    return answer


def old(saved, *keys):
    if saved is None:
        return None
    obj = saved
    for k in keys:
        obj = obj[k]
    check(isinstance(obj, dict))
    return obj


def groups(devices):
    return {g: [d for d in devices if d.group == g] for g in sorted({d.group for d in devices})}


def fit(p, blocks, name, saved):
    by_group = groups([d for d in p.devices if d.label in p.data])
    tests = {
        g: group(p, ds, blocks, name, None, old(saved, "groups", g)) for g, ds in by_group.items()
    }
    error = max(Q(item["distance"]) for item in tests.values())
    return {"groups": tests, "error": str(error), "compatible": error <= p.error}
