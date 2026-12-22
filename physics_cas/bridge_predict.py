"""Frozen transfer, superposition tests and next measurements."""

from fractions import Fraction as Q
from functools import cmp_to_key
from itertools import product

from .bridge_models import check, signed
from .bridge_search import bounds


def compare(x, y):
    """Order signed roots without floating point or factoring radicands."""
    a, b = x
    c, d = y
    left, right = signed(a, d), signed(c, b)
    return (left > right) - (left < right)


def factor(law, row, domain=None, weights=None):
    if weights is None:
        value = law.fits[domain].mapping.evaluate(row.values)
    else:
        value = Q(0)
        for fit, u, w in zip(law.fits, row.values, weights, strict=True):
            if not w:
                continue
            t = fit.mapping.evaluate(u)
            if t is None:
                return None
            value += t * w
    return None if value is None else value * row.kernel(law.a)


def predicted(law, z, e):
    """Measurement range in signed-power coordinates at the training tolerance."""
    a, b = sorted(x * z for x in law.interval(e))
    return a / (1 - e if a < 0 else 1 + e), b / (1 + e if b < 0 else 1 - e)


def evaluate(law, rows, e):
    l, h = law.interval(e)
    checks = {}
    for name, row, z in rows:
        interval = bounds(row, law.k, z)
        if isinstance(interval, str):
            lo, hi = Q(1), Q(0)
        elif interval is None:
            lo, hi = law.interval(e)
        else:
            u, v = interval
            lo, hi = (1 - e) * u, (1 + e) * v
        l, h = max(l, lo), min(h, hi)
        checks[name] = {
            "predicted": str(law.point * z) if z is not None else None,
            "frozen": lo <= law.point <= hi,
            "status": interval if isinstance(interval, str) else "defined",
            "compatible": max(law.interval(e)[0], lo) <= min(law.interval(e)[1], hi),
        }
    return {
        "rows": checks,
        "hits": sum(v["frozen"] for v in checks.values()),
        "joint": list(map(str, (l, h))) if l <= h else None,
    }


def challenge(p, law):
    test = [
        (d.name + "." + r.name, r, factor(law, r, i))
        for i, d in enumerate(p.domains)
        for r in d.test
    ]
    result = {"transfer": evaluate(law, test, p.tolerance)}
    if p.combined:
        mixtures = []
        for weights in product((-1, 0, 1), repeat=len(p.domains)):
            trial = evaluate(
                law, [(r.name, r, factor(law, r, weights=weights)) for r in p.combined], p.tolerance
            )
            mixtures.append({"weights": list(weights), **trial})
        result["combined"] = mixtures
    return result


def worst(bands):
    events = []
    for law_id, (a, b, k) in enumerate(bands):
        events.extend([((a, k), 0, law_id), ((b, k), 1, law_id)])

    def order(x, y):
        return compare(x[0], y[0]) or (x[1] - y[1])

    active = set()
    witness = []
    value = None
    for (v, k), end, j in sorted(events, key=cmp_to_key(order)):
        if end:
            active.remove(j)
        else:
            active.add(j)
            if len(active) > len(witness):
                witness = sorted(active)
                value = [str(v), k]
    return {"worst": len(witness), "ids": witness, "at": value}


def plan(p, laws):
    options = {}
    if laws:
        for i, d in enumerate(p.domains):
            for r in d.probes:
                bands = []
                for law in laws:
                    z = factor(law, r, i)
                    if z is None:
                        break
                    bands.append((*predicted(law, z, p.tolerance), law.k))
                if len(bands) == len(laws):
                    options[d.name + "." + r.name] = worst(bands)
                else:
                    options[d.name + "." + r.name] = {"pole": True}
    usable = [name for name, item in options.items() if "worst" in item]
    key = min(usable, key=lambda name: (options[name]["worst"], name)) if usable else None
    if key and options[key]["worst"] == len(laws):
        key = None
    return {"selected": key, "options": options}


def report(spec, p, counts, profile, laws, best, *, saved=None):
    from .bridge_factor import solve, verify

    separation = None
    if p.separation != "off":
        separation = solve(p) if saved is None else verify(p, saved["separation"])
    cost = sum(len(d.test) + len(d.probes) for d in p.domains) + len(p.combined) * 3 ** len(
        p.domains
    )
    check(cost * len(laws) <= 100000, "Слишком много пар гипотеза–проверка")
    return {
        "format": "physics-cas/bridge/1",
        "input": spec,
        "counts": counts,
        "profile": profile,
        "best": best.describe(p) if best else None,
        "laws": [law.describe(p) | challenge(p, law) for law in laws],
        "plan": plan(p, laws),
        "separation": separation,
    }
