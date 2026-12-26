"""Project calibration ratios. A zero driver frees a coefficient, never divides it."""

from fractions import Fraction as Q

from .coherence_fit import interior, project, span, union
from .contrast import dot
from .latent_lp import add_eq, negate, vector
from .latent_models import axis
from .orbit_models import check


def physical(p, key, t):
    return p.shifts[key].value(t) if key in p.shifts else t


def prior(p, key):
    return span([physical(p, key, s) for s in (-1, 1)], [True, True])


def fractional(rows, driver, numerator, proof):
    """On a nonnegative-driver cone return exact image of its polyhedral part.

    First try driver = 0 at D > 0. Otherwise project (W,1)/driver(W),
    keeping BOTH the rescaling coordinate and rescaled D strictly positive.
    """
    n = len(driver)
    face = list(rows)
    add_eq(face, driver, Q(0))
    test, free = interior(face, {"D": axis(n, n - 1)}, proof)
    if free:
        return {"zero": test, "free": True}, [vector(test, "point")[:-1]]
    cone = [(a + (-b,), Q(0)) for a, b in rows]
    scale = axis(n + 1, n)
    cone.append((negate(scale), Q(0)))
    add_eq(cone, driver + (Q(0),), Q(1))
    axes = {"D": axis(n + 1, n - 1), "scale": scale}
    sol = project(cone, axes, numerator + (Q(0),), proof)
    points = []
    for opt, closed in zip(sol["bounds"], sol["interval"]["closed"], strict=True):
        check("ray" not in opt)
        if not closed:
            continue
        u = vector(opt["margin"], "point")[:-1] if "margin" in opt else vector(opt, "point")
        check(u[-1] > 0 and u[-2] > 0)
        w = tuple(x / u[-1] for x in u[:-1])
        check(dot(driver, w) > 0 and all(dot(a, w) <= b for a, b in rows))
        points.append(w)
    return {"zero": test, "free": False, "perspective": sol}, points


def project_modes(p, rows, rec, proof):
    size = len(p.table.channels) + 1
    m = len(p.drivers)
    starts = []
    rec["profiles"] = {}
    for i, (k, d) in enumerate(p.drivers.items()):
        sign = rec["signs"][i]
        driver = tuple(sign * x for x in d) + (Q(0),) * (m + 1)
        col = axis(size, size - m - 1 + i)
        z = tuple(sign * x for x in col)
        item, candidates = fractional(rows, driver, z, proof)
        if item["free"]:
            interval = prior(p, k)
        else:
            part = item["perspective"]["interval"]
            lo, hi = map(Q, part["ends"])
            check(-1 <= lo <= hi <= 1)
            interval = span([physical(p, k, t) for t in (lo, hi)], part["closed"])
        rec["profiles"][k] = item | {"interval": interval}
        starts.extend(candidates)
    return starts


def attained(p, rec):
    """A fixed sign along a verified segment gives every intermediate ratio."""
    for k, d in p.drivers.items():
        models = rec["models"]
        item = rec["profiles"][k]
        zero = next((i for i, v in enumerate(models) if not dot(d, vector(v, "axis"))), None)
        if zero is not None:
            check(item["free"])
            item.update(free_model=zero, inner=[prior(p, k)])
            continue
        values = [physical(p, k, Q(v["calibration"][k])) for v in models]
        pieces = [span([x, x], [True, True]) for x in values]
        for i, j in rec.get("segments", ()):
            pieces.append(span(sorted((values[i], values[j])), [True, True]))
        item["inner"] = union(pieces)


def collect(p, log, *, zero=False, exact=False):
    inner = {}
    outer = {}
    for k in p.drivers:
        parts = [r["profiles"][k] for r in log if "profiles" in r]
        outer[k] = [prior(p, k)] if zero else union([d["interval"] for d in parts])
        inner[k] = outer[k] if zero or exact else union([v for d in parts for v in d["inner"]])
        check(union(outer[k] + inner[k]) == outer[k])
    return {
        "outer": outer,
        "inner": inner,
        "exact": [k for k in p.drivers if inner[k] and outer[k] == inner[k]],
    }
