"""Exact sign changes and chart exclusions on rational one-dimensional slices."""

import sympy as sp

from .expressions import Expressions, symbols


def isolate(axis, expressions, lower, upper):
    """Order zeros and poles together. Overlapping factors give a single event."""
    if lower >= upper:
        raise ValueError("Требуется возрастающий интервал")
    names, polys = [], []
    for name, expr in expressions.items():
        if expr.free_symbols - {axis} or expr.has(sp.zoo, sp.nan, sp.oo, -sp.oo):
            raise ValueError("Недопустимая подстановка в сечении")
        for kind, term in zip(("zero", "pole"), sp.cancel(expr).as_numer_denom()):
            p = sp.Poly(term, axis, domain=sp.QQ)
            if p.degree() > 0:
                names.append((name, kind))
                polys.append(p)
    roots = (
        sp.intervals(polys, eps=sp.Rational(1, 10**5), inf=lower, sup=upper, strict=True)
        if polys
        else []
    )
    events, segments = [], []

    def segment(x):
        signs = {name: int(sp.sign(expr.subs(axis, x))) for name, expr in expressions.items()}
        segments.append({"after_events": len(events), "sample": str(x), "signs": signs})

    prev = lower
    for (lo, hi), hits in roots:
        if lo > prev or (lo == prev and hi > lo):
            segment((prev + lo) / 2)
        events.append(
            {
                "interval": [str(lo), str(hi)],
                "hits": [
                    {"name": names[i][0], "kind": names[i][1], "order": hits[i]}
                    for i in sorted(hits)
                ],
            }
        )
        prev = hi
    if prev < upper or (roots and roots[-1][0][0] < upper == prev):
        segment((prev + upper) / 2)
    return events, segments


def analyze(options, system, solution, guards):
    if not isinstance(options, dict) or set(options) != {"axis", "direction", "interval", "at"}:
        raise ValueError("Нужны axis, direction, interval и at для сечения")
    axis, direction = (symbols([options[k]])[0] for k in ("axis", "direction"))
    if axis not in system.axes or direction not in system.axes:
        raise ValueError("Нужны координаты карты для axis и direction")
    at = options["at"]
    required = (set(system.axes) | set(solution.variables)) - {axis}
    if not isinstance(at, dict) or set(symbols(list(at))) != required:
        raise ValueError("В at нужны все оставшиеся параметры и координаты, кроме оси")
    env = Expressions(())
    values = {x: env.parse(at[str(x)]) for x in required}
    if any(r.xreplace(values) != 0 for r in solution.relations):
        raise ValueError("Параметры сечения нарушают условия на решение")
    lower, upper = env.vector(options["interval"], 2)
    i = system.axes.index(direction)
    targets = {
        "norm": system.metric.matrix[i, i],
        "determinant": system.metric.matrix.det(method="domain-ge"),
        "curvature": system.evaluate(system.curvature),
        "gauge": system.evaluate(system.gauge),
        "kinetic": system.evaluate(system.kinetic),
    }
    for guard in sorted(guards, key=str):
        v = guard.xreplace(values)
        if v == 0:
            raise ValueError("Всё сечение вне области определения")
        if axis in v.free_symbols:
            targets["guard " + str(guard)] = guard
    exprs = {k: sp.cancel(e.xreplace(values)) for k, e in targets.items()}
    events, segments = isolate(axis, exprs, lower, upper)
    return {
        "expressions": {k: str(v) for k, v in exprs.items()},
        "events": events,
        "segments": segments,
    }
