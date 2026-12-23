"""Exhaustive structure search. Coefficients are shared across all rows."""

from dataclasses import dataclass
from fractions import Fraction as Q

from .contrast import Limit
from .enclose_family import Band
from .implicit_boxes import coarse, coefficients, compile_box, intersect, witness

HALF = Band(Q(1, 2), Q(1, 2))
FULL = Band(Q(0), Q(1))


@dataclass
class Fit:
    model: object
    outer: list
    inner: list
    regions: tuple
    certain: tuple
    point: dict | None

    def report(self):
        bounds = coefficients(self.outer, self.regions)
        if len(self.model.rhs) == 1:
            bounds = (bounds[0].scale(2),)
        out = {
            "status": "witness" if self.point else "unresolved",
            "outer": [r.show() for r in self.regions],
            "inner": [r.show() for r in self.certain],
            "bounds": [r.show() for r in bounds],
        }
        if self.point:
            out["point"] = self.point
        return out


def fit(model, boxes, pieces, prior=None):
    p, q = model.powers
    init = prior.regions if prior else ((HALF,) if p == q else (FULL,))
    first = [] if not prior else prior.outer
    trial = list(first)
    allowed = init
    for box in boxes:
        trial.append(coarse(p, q, box))
        allowed = intersect(trial, allowed, len(trial) - 1)
        if not allowed:
            return None
    outer = list(first)
    inner = [] if not prior else list(prior.inner)
    for box in boxes:
        a, b = compile_box(p, q, box, pieces)
        outer.append(a)
        inner.append(b)
    allowed = intersect(outer, allowed, len(first))
    if not allowed:
        return None
    certain = intersect(inner, allowed)
    point = witness(inner, certain) if certain else None
    if point and p == q:
        point["coefficients"] = [str(1 / Q(point["level"]))]
    return Fit(model, outer, inner, allowed, certain, point)


def fixed(model, point, box, pieces):
    if not point:
        return "unresolved"
    outer, inner = compile_box(*model.powers, box, pieces)
    t, s = Q(point["theta"]), Q(point["level"])
    if inner.at(t).contains(s):
        return "witness"
    return "unresolved" if outer.at(t).contains(s) else "excluded"


def forecast(fit, box, pieces, depth):
    """Cover all response branches within a declared window. Intersecting
    a leaf is necessary only. No prior fit is discarded based on this grid.
    """
    p, q = fit.model.powers
    t = Q(fit.point["theta"]) if fit.point else None
    s = Q(fit.point["level"]) if fit.point else None
    family = []
    frozen = []

    def append(items, r):
        if items and items[-1].hi == r.lo:
            items[-1] = items[-1].hull(r)
        else:
            items.append(r)

    def visit(r, remaining):
        args = box[:-1] + (r,)
        quick = coarse(p, q, args)
        regions = intersect([*fit.outer, quick], fit.regions, len(fit.outer))
        if not regions:
            return
        full, _ = compile_box(p, q, args, pieces)
        if full != quick and not intersect([*fit.outer, full], regions, len(fit.outer)):
            return
        if not remaining or r.lo == r.hi:
            append(family, r)
            if t is not None and full.at(t).contains(s):
                append(frozen, r)
            return
        visit(Band(r.lo, r.mid), remaining - 1)
        visit(Band(r.mid, r.hi), remaining - 1)

    visit(box[-1], depth)
    out = {"family": [v.show() for v in family]}
    if t is not None:
        out["frozen"] = [v.show() for v in frozen]
    return out


def conflict(model, data, pieces):
    """An irreducible outer contradiction. Preserve the actual joint rows."""
    pairs = {k: compile_box(*model.powers, b, pieces) for k, b in data.items()}
    active = dict(pairs)
    init = (HALF,) if len(model.rhs) == 1 else (FULL,)
    for k in pairs:
        trial = [r[0] for key, r in active.items() if key != k]
        if not intersect(trial, init):
            del active[k]
    proper = all(intersect([r[1] for key, r in active.items() if key != k], init) for k in active)
    return {"rows": list(active), "proper_subsets_witnessed": proper}


def validate(f, train, opened, pieces):
    rows = {}
    for k, box in opened.items():
        single = fit(f.model, [box], pieces, f)
        rows[k] = {
            "frozen": fixed(f.model, f.point, box, pieces),
            "family": single.report()["status"] if single else "excluded",
        }
    joint = fit(f.model, list(opened.values()), pieces, f)
    status = [r["frozen"] for r in rows.values()]
    result = joint.report() if joint else {"status": "excluded"}
    if joint is None:
        result["conflict"] = conflict(f.model, train | opened, pieces)
    return {
        "rows": rows,
        "frozen": (
            "excluded"
            if "excluded" in status
            else "unresolved"
            if "unresolved" in status
            else "witness"
        ),
        "joint": result,
    }


def search(problem):
    models = {}
    counts = {"binomial": 0, "trinomial": 0}
    for i, model in enumerate(problem.library):
        counts["binomial" if len(model.rhs) == 1 else "trinomial"] += 1
        f = fit(model, list(problem.train.values()), problem.pieces)
        if not f:
            continue
        if (
            len(models) >= 512
            or (len(models) + 1) * len(problem.probes) * 2**problem.depth > 100000
        ):
            raise Limit(
                "Много возможных законов или прогнозов, добавьте данные или уменьшите степень и depth"
            )
        record = model.describe(problem.names) | {"training": f.report()}
        if problem.probes:
            record["predictions"] = {
                k: forecast(f, b, problem.pieces, problem.depth) for k, b in problem.probes.items()
            }
        models[str(i)] = record
    return counts, models
