"""Design a probe that could falsify a nested hypothesis under bounded errors."""

from itertools import pairwise

import sympy as sp

from . import matter
from .bands import Band
from .measure_models import number
from .responses import Reading
from .strict import Edge, Segment, clip, expand, merge, subtract


def distance(large, small):
    """Supremum over large of distance to small. Endpoint openness affects
    equality cases, handled separately by exact set subtraction.
    """
    a, b = merge(large), merge(small)
    if not a or not b:
        raise ValueError("Для выбора измерения нужны два непустых класса")
    if (a[0].lower.value is None and b[0].lower.value is not None) or (
        a[-1].upper.value is None and b[-1].upper.value is not None
    ):
        return sp.oo
    farthest = sp.S.Zero
    for seg in a:
        # Only the midpoint between consecutive components and the ends
        # of a component can maximize the piecewise-linear distance.
        candidates = [e.value for e in (seg.lower, seg.upper) if e.value is not None]
        for p, q in pairwise(b):
            mid = (p.upper.value + q.lower.value) / sp.Integer(2)
            if (seg.lower.value is None or seg.lower.value <= mid) and (
                seg.upper.value is None or mid <= seg.upper.value
            ):
                candidates.append(mid)
        for x in candidates:
            distances = [
                max(
                    0,
                    s.lower.value - x if s.lower.value is not None else 0,
                    x - s.upper.value if s.upper.value is not None else 0,
                )
                for s in b
            ]
            farthest = max(farthest, min(distances))
    return farthest


def evaluate(large, small, error, window=None):
    if error <= 0:
        raise ValueError("Требуется положительная погрешность")
    if subtract(small, large):
        raise ArithmeticError("Нарушена вложенность классов")
    # Restrict only the alternative truth. Do not artificially truncate
    # the null model against which a future measurement will be tested.
    if window is not None:
        large = clip(large, *window)
    gap = distance(large, small) if large else sp.S.Zero

    def dump(segs):
        return [s.describe() for s in segs]

    return gap / (2 * error), {
        "gap": str(gap),
        "error": str(error),
        "robust_true": dump(subtract(large, expand(small, 2 * error))),
        "readouts": dump(subtract(expand(large, error), expand(small, error))),
    }


def _segments(records):
    def edge(x):
        return Edge(sp.Rational(x["value"]) if x["value"] is not None else None, x["included"])

    return [Segment(edge(s["lower"]), edge(s["upper"])) for s in records]


def _pick(seg, step):
    if seg.lower.value is None:
        return seg.upper.value - step if seg.upper.value is not None else sp.S.Zero
    if seg.upper.value is None:
        return seg.lower.value + step
    return (seg.lower.value + seg.upper.value) / 2


def _settings(spec):
    if not isinstance(spec, dict):
        return number(spec), None
    if (
        set(spec) != {"error", "window"}
        or not isinstance(spec["window"], list)
        or len(spec["window"]) != 2
    ):
        raise ValueError("Задайте error и две границы window")
    a, b = map(number, spec["window"])
    if a > b:
        raise ValueError("Перепутаны границы window")
    return number(spec["error"]), (a, b)


def plan(errors, forecasts, probes, groups, charges, proof):
    if not charges or not isinstance(errors, dict) or not errors or set(errors) - set(probes):
        raise ValueError("Для design нужны composition и новые пробы без omit")
    tolerances = {name: _settings(v) for name, v in errors.items()}
    if min(e for e, _ in tolerances.values()) <= 0:
        raise ValueError("Требуется положительная погрешность")
    reports = {}
    scores = {}
    for name in sorted(errors):
        fits = forecasts[name]["composition"]
        if not fits["single"]:
            status = "ALREADY_REJECTED" if fits["any"] else "NO_FIT"
            return {"status": status, "winners": [], "probes": {}}
        score, record = evaluate(
            _segments(fits["any"]), _segments(fits["single"]), *tolerances[name]
        )
        scores[name] = score
        reports[name] = {**record, "critical_scale": str(score)}
    usable = [k for k in reports if reports[k]["robust_true"]]
    best = max((scores[k] for k in usable), default=None)
    winners = [k for k in usable if scores[k] == best]
    result = {
        "status": "PLANNED" if winners else "INSUFFICIENT",
        "probes": reports,
        "winners": winners,
    }
    if winners:
        name = winners[0]
        error, _ = tolerances[name]
        y = _pick(_segments(reports[name]["robust_true"])[0], error)
        probe = probes[name]
        point = Reading(name, probe.source, Band(probe.band.row, y, y))
        training = {s: list(rs) for s, rs in groups.items()}
        training[probe.source].append(point)
        fit = matter.analyze(charges, training, proof)
        if fit["minimum"] != 2:
            raise ArithmeticError("Не удалось построить отличающий пример")
        result["synthetic"] = {"probe": name, "true": str(y), "fit": fit}
    return result
