"""Project the amplitudes of a coherent quadratic field into the clock test."""

from collections import Counter
from fractions import Fraction as Q

from .contrast import dot
from .levels_models import interval, number
from .mirror_models import label, parse
from .tone_circle import check


def absolute(span):
    a, b = min(span), max(span)
    return Q(0) if a <= 0 <= b else min(abs(a), abs(b)), max(abs(a), abs(b))


def response(p, axis, extra=None):
    # The combined slope is affine in each matching coefficient separately.
    if extra is None:
        forms = {c[-1] for c in p.corners}
    else:
        # The nuisance response and the main response must use the same
        # underlying matching parameters at each vertex.
        second, weights = extra
        forms = {
            tuple(u + w * v for u, v in zip(a[-1], b[-1], strict=True))
            for a, b in zip(p.corners, second.corners, strict=True)
            for w in weights
        }
    nominal = dot(axis[1:], p.nominal[-1]) / axis[0]
    lo, hi = absolute([dot(axis[1:], u) / axis[0] for u in forms])
    return abs(nominal), lo, hi


def project(model, field, period, inner, outer):
    check(isinstance(model, dict) and "opened" not in model)
    required = {"gain", "fractions", "predict"}
    check(isinstance(field, dict) and required <= field.keys() <= required | {"leakage"})
    gain = number(field["gain"])
    fractions = field["fractions"]
    check(gain > 0 and isinstance(fractions, list) and 1 <= len(fractions) <= 16)
    fractions = tuple(map(number, fractions))
    check(len(set(fractions)) == len(fractions) and 0 < min(fractions) and max(fractions) <= 1)
    p = parse(model)
    other = field["predict"]
    check(other != model["variation"] and other in model["slopes"])
    # Only the chosen variation changes, so both problems use the same axes.
    q = parse(model | {"variation": other})
    check(q.axes == p.axes)
    amp = gain * period**2
    extra = None
    if "leakage" in field:
        span = interval(field["leakage"])
        check(span[0] <= 0 <= span[1])
        extra = q, span
    rows = [(label(x), response(p, x, extra), response(q, x)) for x in p.axes]
    predictions = {}
    for frac in fractions:
        categories = Counter()
        fixed = Counter()
        best = {}
        for k, (base, lo, hi), (ref, low, high) in rows:
            f = frac * amp
            for key, a, b, data, u, v in [
                ("nominal", base, base, fixed, ref, ref),
                ("box", lo, hi, categories, low, high),
            ]:
                if outer is not None and f * a > outer:
                    data["rejected"] += 1
                    continue
                if inner is None or f * b <= inner:
                    data["inside"] += 1
                else:
                    data["gap"] += 1
                if key not in best:
                    best[key] = [f * u, f * v, k, k]
                else:
                    if best[key][0] > f * u:
                        best[key][0], best[key][2] = f * u, k
                    if best[key][1] < f * v:
                        best[key][1], best[key][3] = f * v, k
        projection = {
            k: {"hull": [str(a), str(b)], "profiles": [x, y]} for k, (a, b, x, y) in best.items()
        }
        fields = ("inside", "gap", "rejected")
        predictions[str(frac)] = {
            "nominal": {k: fixed[k] for k in fields},
            "box": {k: categories[k] for k in fields},
            "enclosure": projection,
        }

    def limit(key):
        values = [r[key] for _, r, _ in rows]
        i = values.index(min(values))
        return {
            "weakest": rows[i][0],
            "response": str(values[i]),
            "fraction_upper": None
            if outer is None or not values[i]
            else str(outer / (amp * values[i])),
        }

    return {
        "profiles": len(rows),
        "amplitude_factor": str(amp),
        "fractions": predictions,
        "nominal": limit(0),
        "box": limit(1),
        "predict": other,
        "variation": model["variation"],
    }
