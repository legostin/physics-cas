"""Single-channel return test for X_tt = (a ∂rr + b ∂r) X - V X.

Initial displacement is a single unit field, constant near the readout,
with no drive. D = -X_itt(0) = V_ii. The fourth derivative measures
(V²)_ii minus the spatial derivative of D. The diagonal reading must
be used consistently in the stencil and D².
"""

from fractions import Fraction as Q

from .feedback_models import check, num, vector
from .feedback_time import pair, product, total


def span(raw):
    y, w = vector(raw, 2)
    check(w >= 0)
    return y - w, y + w


def show(interval):
    return list(map(str, interval))


def quadratic(bounds, k):
    l, h = bounds

    def value(x):
        return k * x - x * x

    z = min(max(k / 2, l), h)
    low = min((value(x), x) for x in (l, h))
    return (low[0], value(z)), [str(low[1]), str(z)]


def classify(bounds):
    l, h = bounds
    return "positive" if l > 0 else "negative" if h < 0 else "unresolved"


def analyze(spec):
    check(
        isinstance(spec, dict)
        and spec.get("kind") == "echo"
        and set(spec)
        in ({"kind", "diagonal", "fourth", "curvature"}, {"kind", "diagonal", "fourth", "spatial"})
    )
    diagonal = span(spec["diagonal"])
    fourth = span(spec["fourth"])
    apparent = total([fourth, quadratic(diagonal, Q(0))[0]])
    result = {"apparent": show(apparent)}
    if "curvature" in spec:
        if spec["curvature"] == "?":
            return result | {"range": None, "sign": "unresolved"}
        bounds = total([apparent, span(spec["curvature"])])
    else:
        s = spec["spatial"]
        check(isinstance(s, dict) and set(s) == {"operator", "third", "fourth", "samples"})
        a, b = vector(s["operator"], 2)
        m3, m4 = num(s["third"]), num(s["fourth"])
        check(
            a >= 0
            and min(m3, m4) >= 0
            and isinstance(s["samples"], list)
            and 1 <= len(s["samples"]) <= 32
        )
        trials = []
        ranges = []
        seen = set()
        for row in s["samples"]:
            check(isinstance(row, list) and len(row) == 4)
            h, minus, plus, err = row
            h, err = num(h), num(err)
            check(h > 0 and err >= 0 and h not in seen)
            seen.add(h)
            c0 = -2 * a / h**2
            cm = a / h**2 - b / (2 * h)
            cp = a / h**2 + b / (2 * h)
            remainder = h * h * (a * m4 / 12 + abs(b) * m3 / 6)
            curved, arg = quadratic(diagonal, c0)
            offset = total([fourth, curved, (-remainder, remainder)])
            width = offset[1] - offset[0] + 2 * err * (abs(cm) + abs(cp))
            trial = {
                "step": str(h),
                "width": str(width),
                "remainder": str(remainder),
                "weights": show((cm, c0, cp)),
                "diagonal_extrema": arg,
                "range": None,
            }
            if (minus, plus) != ("?", "?"):
                l, r = num(minus), num(plus)
                interval = total(
                    [
                        offset,
                        product(pair(cm), (l - err, l + err)),
                        product(pair(cp), (r - err, r + err)),
                    ]
                )
                check(interval[1] - interval[0] == width)
                ranges.append(interval)
                trial["range"] = show(interval)
            trials.append(trial)
        result["trials"] = trials
        result["best"] = min(trials, key=lambda item: Q(item["width"]))["step"]
        if not ranges:
            return result | {"range": None, "sign": "unresolved"}
        bounds = max(l for l, _ in ranges), min(h for _, h in ranges)
        if bounds[0] > bounds[1]:
            return result | {"range": None, "sign": "inconsistent"}
    return result | {"range": show(bounds), "sign": classify(bounds)}
