"""Propagate the fitted family and one jointly consistent witness separately."""

from fractions import Fraction as Q

from .contrast import dot
from .drive_fit import old
from .drive_models import check
from .enclose_family import Band
from .feedback_graphs import fit
from .linear_family import readings

ZERO = Band(Q(0), Q(0))


def joint_rows(p):
    """Append first-step tests only for a joint consistency check after opening."""
    rows, outputs = p.training()
    for key, table in sorted(p.observed.items()):
        run = p.tests[key]
        rows.extend(p.design(run))
        for i, column in enumerate(outputs):
            column.append(run.profile.values[run.site] * run.directions[0][i] - table[0][i])
    return [readings(rows, y, p.error) for y in outputs]


def first_steps(p, saved):
    tests = [
        fit(rows, tuple(range(p.width)), old(saved, "tests", i))
        for i, rows in enumerate(joint_rows(p))
    ]
    return {
        "tests": [{"fit": item} for item in tests],
        "compatible": all("conflict" not in item for item in tests),
    }


def forecast(p, run, fit):
    basis, P = run.profile.space
    n = p.size
    size = P.rows * n
    powers = [P**m * run.profile.step**h for m, h in p.terms]
    blocks = {}
    # Space-major coordinates. A bounded spatial combination can be observable
    # even when individual coefficients are completely unidentifiable.
    for a in range(P.rows):
        for b in range(P.rows):
            weights = [Q(A[a, b]) for A in powers]
            if not any(weights):
                continue
            for j in range(n):
                g = tuple(x if j == k else Q(0) for x in weights for k in range(n))
                if P.rows == 1 or fit.null:
                    tight = fit.project(g)
                    if tight is None:
                        return {
                            "dimension": P.rows,
                            "status": "unbounded_operator",
                            "goal": list(map(str, g)),
                        }
                    limits = list(map(Band.parse, tight))
                else:
                    limits = [
                        sum(
                            (
                                Band.parse(r[i]).scale(w)
                                for r, w in zip(fit.ranges, g, strict=True)
                                if w
                            ),
                            ZERO,
                        )
                        for i in range(n)
                    ]
                for i, r in enumerate(limits):
                    value = dot(g, fit.point[i])
                    check(r.contains(value))
                    blocks[a * n + i, b * n + j] = (r, value)

    def propagate(enclose):
        x = list(run.directions[0]) + [Q(0)] * (size - n)
        if enclose:
            x = [Band(v, v) for v in x]
        prev = x
        out = []
        for _ in range(run.steps):
            v = [t + t - s for t, s in zip(x, prev, strict=True)]
            for (i, j), (interval, value) in blocks.items():
                v[i] = v[i] - (
                    (interval * x[j]).scale(p.dt**2) if enclose else p.dt**2 * value * x[j]
                )
            prev, x = x, v
            row = []
            for i in range(n):
                y = ZERO if enclose else Q(0)
                for a in range(P.rows):
                    w = Q(basis[run.site, a])
                    t = x[a * n + i]
                    y = y + (t.scale(w) if enclose else t * w)
                row.append(y.show() if enclose else str(y))
            out.append(row)
        return out

    return {
        "dimension": P.rows,
        "status": "outer",
        "bands": propagate(True),
        "witness": propagate(False),
    }


def assess(predicted, table, error):
    if predicted["status"] != "outer":
        return {"status": "unresolved"}
    compatible = True
    for k, row in enumerate(table):
        for j, y in enumerate(row):
            b = Band.parse(predicted["bands"][k][j])
            w = Q(predicted["witness"][k][j])
            check(b.contains(w))
            if not b.meet(Band(y - error, y + error)):
                return {"status": "excluded", "step": k + 1, "field": j}
            compatible &= abs(w - y) <= error
    return {"status": "witness" if compatible else "unresolved"}


def grid_conflicts(p):
    """A shared linear response R(q) must match proportional modal launches,
    independently of the choice of powers in the search library.
    """
    groups = {}
    conflicts = []
    for key, table in sorted((p.data | p.opened).items()):
        run = p.runs[key]
        f = run.profile
        x = f.values[run.site]
        if not x:
            continue
        w = f.spatial(1)
        q = w[run.site] / x
        if any(a != q * b for a, b in zip(w, f.values, strict=True)):
            continue
        for j, (d, row) in enumerate(zip(run.directions, table, strict=True)):
            first = next(v for v in d if v)
            scale = x * first
            direction = tuple(v / first for v in d)
            for i, y in enumerate(row):
                value = y / scale
                error = p.error / abs(scale)
                record = {
                    "run": key,
                    "launch": j,
                    "value": str(value),
                    "error": str(error),
                    "scale": str(scale),
                    "step": str(f.step),
                }
                group = groups.setdefault((q, direction, i), [])
                for past in group:
                    if past["step"] == record["step"]:
                        continue
                    a, b = sorted((past, record), key=lambda r: Q(r["value"]))
                    gap = Q(b["value"]) - Q(b["error"]) - Q(a["value"]) - Q(a["error"])
                    if gap > 0:
                        conflicts.append(
                            {
                                "q": str(q),
                                "direction": list(map(str, direction)),
                                "field": p.fields[i],
                                "gap": str(gap),
                                "readings": [a, b],
                            }
                        )
                group.append(record)
    return conflicts
