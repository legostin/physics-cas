"""Diagnose an exclusion by freeing entire fields at the measured coordinates."""

from fractions import Fraction as Q

from . import repair_fit as lp
from .repair_models import Band
from .resolve_models import affine
from .transport_models import TIME, check, num


def observations(p, spec):
    answer = []
    for r, band in zip(spec["data"], p.train, strict=True):
        t = num(r[2])
        expr = p.channels[r[1]][0].subs(TIME, t)
        form = affine(expr, (*p.names, *p.states))
        answer.append((t, form, band))
    return answer


def relaxed(p, readings, kept):
    """One shared unknown per (free field, coordinate), even across instruments."""
    n = len(p.names)
    local = {}
    propagated = {}
    for t, form, _ in readings:
        for state, coef in zip(p.states, form.row[n:], strict=True):
            if coef:
                if str(state) in kept:
                    if (state, t) not in propagated:
                        propagated[state, t] = affine(p.states[state].subs(TIME, t), p.names)
                else:
                    local.setdefault((state, t), n + len(local))
    rows = []
    for t, form, b in readings:
        coef = [*form.row[:n], *([Q(0)] * len(local))]
        fixed = form.offset
        for state, w in zip(p.states, form.row[n:], strict=True):
            if w and str(state) in kept:
                f = propagated[state, t]
                fixed += w * f.offset
                for j, y in enumerate(f.row):
                    coef[j] += w * y
            elif w:
                coef[local[state, t]] = w
        rows.append(Band(b.name, tuple(coef), fixed, b.y, b.width))
    return rows


def columns(rows):
    return tuple(i for i, col in enumerate(zip(*(r.row for r in rows), strict=True)) if any(col))


def diagnose(p, spec, saved=None):
    readings = observations(p, spec)
    fields = list(map(str, p.states))
    trials = []

    def test(rows):
        ids = columns(rows)
        item = lp.fit(rows, ids) if saved is None else saved["trials"][len(trials)]
        lp.validate_fit(rows, ids, item)
        trials.append(item)
        return "conflict" in item

    if not test(p.train):
        return {"trials": trials, "unrestricted": True}
    for field in tuple(fields):
        choice = [f for f in fields if f != field]
        if test(relaxed(p, readings, choice)):
            fields = choice
    rows = relaxed(p, readings, fields)
    check(test(rows))
    # Start with only the rows in the separating certificate.
    use = lp.unpack(trials[-1]["conflict"], len(rows))
    rows = [r for i, r in enumerate(rows) if i in use]
    for r in tuple(rows):
        others = [x for x in rows if x != r]
        if others and test(others):
            rows = others
    check(test(rows))
    weights = lp.unpack(trials[-1]["conflict"], len(rows))
    center, width = lp.interval(rows, weights)
    return {
        "unrestricted": False,
        "trials": trials,
        "fields": fields,
        "contrast": {r.name: str(weights[i]) for i, r in enumerate(rows)},
        "center": str(center),
        "width": str(width),
    }
