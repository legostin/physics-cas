"""Construct complete measurement tables and a factorization for each surviving support."""

from fractions import Fraction as Q

from .contrast import dot
from .latent_lp import group, merge, vector
from .latent_models import axis, check


def sign(v):
    return int(v > 0) - int(v < 0)


def strings(row):
    return list(map(str, row))


def realize(p, names, mode, point):
    """Interpolate between extremal readings on each row, then explicitly split the matrix."""
    u = point[: p.n]
    check(any(u))
    b = point[p.n : p.n + len(names)]
    bound = point[-1] if mode == "radius" else Q(0)
    missing = point[-1] if p.missing and mode == "project" else Q(0)
    pivot = next(j for j, x in enumerate(u) if x)
    profile = p.profile or tuple(q / u[pivot] for q in axis(p.n, pivot))
    check(dot(profile, u) == 1 or (p.profile and not names))
    # Each residual row lies in the hyperplane annihilated by u.
    rest = [j for j in range(p.n) if j != pivot]
    basis = [
        tuple(x - y * u[j] / u[pivot] for x, y in zip(axis(p.n, j), axis(p.n, pivot), strict=True))
        for j in rest
    ]
    fitted = {}
    for i, r in enumerate(p.rows):
        values = list(r.values)
        if p.missing and r.name == p.missing[0]:
            values[p.missing[1]] = (missing, Q(0))
        factors = []
        for key in names:
            v, e = p.effects[key][i]
            factors.append((v, e + (bound * abs(v) if key == p.anchor else Q(0))))
        entries = values + factors
        coeff = tuple(dot(f, u) for f in r.frame) + tuple(-x for x in b)
        width = sum(e * abs(x) for (_, e), x in zip(entries, coeff, strict=True))
        mean = dot(tuple(v for v, _ in entries), coeff)
        check(abs(mean) <= width)
        scale = -mean / width if width else Q(0)
        realized = [v + scale * e * sign(x) for (v, e), x in zip(entries, coeff, strict=True)]
        readings = realized[: len(values)]
        effects = realized[len(values) :]
        y = r.project(readings)
        response = dot(b, effects)
        residual = [v - response * f for v, f in zip(y, profile, strict=True)]
        loadings = [residual[j] for j in rest]
        check(
            all(
                dot(col, loadings) == value
                for col, value in zip(zip(*basis, strict=True), residual, strict=True)
            )
        )
        fitted[r.name] = {
            "readings": strings(readings),
            "signature": strings(effects),
            "response": str(response),
            "loading": strings(loadings),
        }
    return {
        "normal": strings(u),
        "coefficients": dict(zip(names, strings(b), strict=True)),
        "profile": strings(profile),
        "basis": list(map(strings, basis)),
        "rows": fitted,
    }


def witness(g):
    return next((vector(l, "point") for l in g["leaves"] if "point" in l), None)


def trial(p, names, blind):
    out = {"effects": list(names)}
    if p.anchor and not p.target:
        g = group(p, names, "radius")
        item = min((l for l in g["leaves"] if "minimum" in l), key=lambda l: Q(l["minimum"]))
        out.update(proof=g, radius=item["minimum"])
        if Q(item["minimum"]) >= 1:
            # At 100 percent the zero signature is always admissible in the relaxation.
            return out | {"status": "no_subunit_fit"}
        sample = vector(item["bound"], "point")
        return out | {"status": "possible", "model": realize(p, names, "radius", sample)}
    if not (p.missing or p.profile or p.anchor):
        g = group(p, names, "base")
        sample = witness(g)
        out["proof"] = g
        if not sample:
            return out | {"status": "excluded"}
        return out | {"status": "possible", "model": realize(p, names, "base", sample)}
    if p.missing:
        blind = group(p, names, "silent")
        out["silent"] = blind
    if blind and (sample := witness(blind)):
        active = tuple(blind["effects"])
        if p.profile and p.target not in names:
            ranges = [["0", "0"]]
        else:
            ranges = [[None, None]]
        return out | {
            "status": "possible",
            "ranges": ranges,
            "model": realize(p, active, "silent", sample),
        }
    g = group(p, names, "project")
    out["proof"] = g
    leaves = [l for l in g["leaves"] if "range" in l]
    if not leaves:
        return out | {"status": "excluded"}
    sample = vector(leaves[0]["bounds"][0], "point")
    return out | {
        "status": "possible",
        "ranges": merge([l["range"] for l in leaves]),
        "model": realize(p, names, "project", sample),
    }


def search(p):
    blind = group(p, (), "silent") if p.profile else None
    out = {"silent": blind} if blind else {}
    tests = [trial(p, names, blind) for names in p.supports()]
    ok = [t for t in tests if t["status"] == "possible"]
    out.update(trials=tests, status="possible" if ok else "excluded")
    if not ok:
        if p.anchor and not p.target:
            out.update(status="no_subunit_fit")
        return out
    if p.anchor and not p.target:
        best = min(Q(t["radius"]) for t in ok)
        out["radius"] = str(best)
        ok = [t for t in ok if Q(t["radius"]) == best]
    if p.missing or p.target:
        out["ranges"] = merge([span for t in ok for span in t["ranges"]])
    size = min(len(t["effects"]) for t in ok)
    out["minimal"] = [t["effects"] for t in ok if len(t["effects"]) == size]
    return out
