"""Critical tolerance for structural identifiability with a fixed observation history."""

from fractions import Fraction as Q
from itertools import combinations

from . import repair_fit as lp
from .cone import maximize
from .contrast import dot
from .resilient_models import check


def threshold(pairs, n, saved):
    """Only future bands scale. A dual with zero future width excludes all scales."""
    rows = [r for _, r in pairs]
    fixed = [r.width if len(groups) == 1 else Q(0) for groups, r in pairs]
    rates = [r.width - w for w, r in zip(fixed, rows, strict=True)]
    if saved is None:
        if not rows:
            item = {"scale": "0", "point": ["0"] * n, "dual": {}}
        else:
            columns = [tuple(t for r in rows for t in (r.row[j], -r.row[j])) for j in range(n)]
            columns += [tuple(-x for x in col) for col in columns]
            columns.append(tuple(-w for w in rates for _ in range(2)))
            rhs = tuple(
                t
                for r, w in zip(rows, fixed, strict=True)
                for t in (w + r.residual, w - r.residual)
            )
            sol = maximize(columns, rhs, [0] * (2 * n) + [-1])
            w = lp.pack(
                {
                    i: b - a
                    for i, (a, b) in enumerate(zip(sol.prices[::2], sol.prices[1::2], strict=True))
                }
            )
            item = {"dual": w}
            if sol.feasible:
                item.update(
                    scale=str(sol.x[-1]), point=[str(sol.x[j] - sol.x[n + j]) for j in range(n)]
                )
    else:
        item = saved["limit"]
    w = lp.unpack(item["dual"], len(rows))
    check(all(not lp.column(rows, w, j) for j in range(n)))
    gap = sum((v * rows[j].residual - abs(v) * fixed[j] for j, v in w.items()), Q(0))
    rate = sum((abs(v) * rates[j] for j, v in w.items()), Q(0))
    if "scale" in item:
        t = Q(item["scale"])
        x = tuple(map(Q, item["point"]))
        check(set(item) == {"scale", "point", "dual"} and len(x) == n and t >= 0)
        check(
            all(
                abs(dot(x, r.row) - r.residual) <= a + t * b
                for r, a, b in zip(rows, fixed, rates, strict=True)
            )
        )
        check(not t or (rate > 0 and gap == t * rate))
        if not t:
            w = {}
    else:
        check(set(item) == {"dual"} and not rate and gap > 0)
    return {"limit": item}, set(w)


def margin(p, models, saved=None):
    from .resilient_fit import cover

    proof = []
    best = None
    for supports in combinations(models, 2):
        old = None if saved is None else saved["proof"][len(proof)]["nodes"]
        nodes = list(cover(p, supports, range(len(p.menu)), old, precision=True))
        for j, node in enumerate(nodes):
            if "scale" in node["limit"]:
                key = (Q(node["limit"]["scale"]), len(proof), j)
                if best is None or key < best:
                    best = key
        proof.append({"supports": [list(v) for v in supports], "nodes": nodes})
    result = {"proof": proof}
    if best is not None:
        result.update(scale=str(best[0]), witness=list(best[1:]))
    return result
