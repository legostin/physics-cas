"""Extract short, offset-free decision rules from a successful joint design."""

from dataclasses import replace
from itertools import product
from math import gcd, prod

from .contrast import dot
from .power_models import q, z
from .rational_box import Ratio


def fractions(p, m, keys):
    values = []
    for key in keys:
        label, a, b, _, _ = p.points[key]
        sub = {q: a, z: b}
        values.append((m.channels[p.detectors[label].mode].subs(sub), m.det.subs(sub)))
    return values


def cross(p, m, keys):
    pairs = fractions(p, m, keys)
    den = prod(d for _, d in pairs)
    cols = [n * prod(x[1] for j, x in enumerate(pairs) if j != i) for i, (n, _) in enumerate(pairs)]
    return cols, den


def controls(p, m, keys):
    # Compile each column in a single shared basis *before* looking for weights.
    cols, den = cross(p, m, keys)
    try:
        ratios = [Ratio.compile(c, den, m.params) for c in cols]
    except ValueError:
        return
    deg = tuple(max(axis) for axis in zip(*(r.degrees for r in ratios), strict=True))
    if prod(i + 1 for i in deg) > 1024:
        return
    vectors = []
    for r in ratios:
        a, b = replace(r, degrees=deg).controls(m.bounds)
        if min(b) <= 0:
            return
        vectors.append([x / y for x, y in zip(a, b, strict=True)])
    return tuple(zip(*vectors, strict=True))


def weights(n):
    for size in range(1, 7):
        for prefix in product(range(-size, size + 1), repeat=n - 1):
            w = (*prefix, -sum(prefix))
            if next((v for v in w if v), 0) > 0 and sum(map(abs, w)) == 2 * size and gcd(*w) == 1:
                yield w


def discover(p, plan):
    out = {}
    keys = plan["selected"]
    if not 2 <= len(keys) <= 4 or len({p.points[k][0] for k in keys}) != 1:
        return out
    label = p.points[keys[0]][0]
    g = p.detectors[label].gain.lo
    errors = [p.points[k][3] for k in keys]
    for pair in plan["separated"]:
        a, b = pair.split("|")
        left, right = (controls(p, p.models[k], keys) for k in (a, b))
        if not left or not right:
            continue
        for w in weights(len(keys)):
            noise = dot(map(abs, w), errors)
            x = [dot(w, t) for t in left]
            y = [dot(w, t) for t in right]
            if min(x) * g > noise and -max(y) * g > noise:
                bounds = (min(x), -max(y))
            elif -max(x) * g > noise and min(y) * g > noise:
                w = tuple(-v for v in w)
                bounds = (-max(x), min(y))
            else:
                continue
            out[pair] = {
                "weights": dict(zip(keys, w, strict=True)),
                "noise": str(noise),
                "gain_floor": str(g),
                "signal_bounds": list(map(str, bounds)),
                "margins": [str(g * r - noise) for r in bounds],
            }
            break
    return out
