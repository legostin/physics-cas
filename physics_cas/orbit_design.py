"""Sharp minimax design under one common material law for two different sources."""

from fractions import Fraction as Q
from itertools import product

from .coherence_design import minimax
from .coherence_rank import Design
from .contrast import dot
from .latent_fit import strings
from .latent_lp import add_eq, linear, negate, vector
from .orbit_models import check


def difference(p, s):
    other = next(k for k in p.charges if k != s)
    return tuple(x - y for x, y in zip(p.charges[s], p.charges[other], strict=True))


def section(p, s, proof, *, shared=False):
    """A strict ray in the product cones, pointing into positive source contrast.
    Try to leave every old local center fixed. The fallback is uniform over centers."""
    h = difference(p, s)
    m = len(h)
    n = m - len(p.drivers)
    obs = p.table.observations.values()
    local = [
        (tuple(map(Q, r.band.row)), Q(r.band.lo + r.band.hi) / 2) for r in obs if r.source == s
    ]
    if shared:
        if not all(r.band.lo <= 0 <= r.band.hi for r in obs):
            return None
        local = [(tuple(map(Q, r.band.row)), Q(0)) for r in obs]
    remote = all(r.band.lo <= 0 <= r.band.hi for r in obs if r.source != s)
    zero = (Q(0),) * m
    for conditional in (True,) if shared else (True, False):
        if conditional and not remote:
            continue
        through = [(zero, Q(0))]
        kernel = [(negate(h), Q(-1))]
        if conditional:
            for a, b in local:
                add_eq(through, a, b)
                add_eq(kernel, a, Q(0))
        base = linear(through, zero)
        if "conflict" in base:
            continue
        for signs in product((1, -1), repeat=len(p.drivers)):
            rows = kernel.copy()
            for i, (d, sign) in enumerate(zip(p.drivers.values(), signs, strict=True)):
                for side in (-1, 1):
                    tail = tuple(Q(side * (j == i)) for j in range(m - n))
                    rows.append((tuple(-sign * v for v in d) + tail, Q(-1)))
            ray = linear(rows, zero)
            if "point" in ray:
                if proof:
                    proof.feasible(through, vector(base, "point"))
                    proof.feasible(rows, vector(ray, "point"))
                return {
                    "fixed_centers": conditional,
                    "base": base["point"],
                    "ray": ray["point"],
                    "signs": list(signs),
                }
    if shared:
        return None
    raise ArithmeticError("Не удалось построить внутренний луч")


def split(p, s, x, ratio=Q(0)):
    """Reconstruct a one-field action. s has gain sqrt(denominator).
    The other gain is ratio times that value. The lifted point is gain times axis."""
    h = difference(p, s)
    gap = dot(h, x)
    if ratio == 1:
        check(not gap)
        denominator = Q(1)
    else:
        denominator = gap / (1 - ratio)
    return realize(p, s, x, denominator, {k: 1 if k == s else ratio for k in p.charges})


def realize(p, s, x, denominator, ratios):
    n = len(x) - len(p.drivers)
    check(denominator > 0)
    offset = denominator - dot(p.charges[s], x)
    for k, b in p.charges.items():
        check(offset + dot(b, x) == denominator * ratios[k])
    calibration = {}
    for j, (name, d) in enumerate(p.drivers.items()):
        nominal = dot(d, x[:n])
        z = x[n + j]
        check(abs(z) <= abs(nominal))
        calibration[name] = str(z / nominal) if nominal else "0"
    return {
        "axis": strings(x[:n]),
        "universal": str(offset),
        "denominator": str(denominator),
        "calibration": calibration,
    }


def witness(p, sec, s, sol, proof, ratio=Q(0)):
    """C + R(TU ± V), R >= 1. A blind V gives arbitrarily large gaps."""
    c, u = vector(sec, "base"), vector(sec, "ray")
    v = vector(sol, "blind" if "blind" in sol else "extreme")
    h = difference(p, s)
    n = len(h) - len(p.drivers)
    t = 1 + (abs(dot(h, c)) + abs(dot(h, v))) / dot(h, u)
    for i, d in enumerate(p.drivers.values()):

        def norm(w, d=d, i=i):
            return abs(dot(d, w[:n])) + abs(w[n + i])

        margin = abs(dot(d, u[:n])) - abs(u[n + i])
        t = max(t, 1 + (norm(c) + norm(v)) / margin)
    pair = []
    for sign in (1, -1):
        x = tuple(b + t * y + sign * z for b, y, z in zip(c, u, v, strict=True))
        model = split(p, s, x, ratio)
        if proof:
            proof.model(p, x, model, {k: 1 if k == s else ratio for k in p.charges})
        pair.append(model)
    return {"offset_scale": str(t), "models": pair}


def persistent(p, chart, proof):
    """Try a second, stricter construction. Both amplitudes stay nonzero,
    all original bands are honored, and even every probe together fails."""
    names = [*p.observations, *p.probes]
    result = {}
    for direction in chart.nullspace(names, proof):
        v = tuple(Q(direction.get(k, 0)) for k in p.table.channels)
        for k, r in p.table.targets.items():
            a = dot(v, tuple(map(Q, r.band.row)))
            if not a or k in result:
                continue
            sec = section(p, r.source, proof, shared=True)
            if sec is None:
                continue
            sol = {"blind": strings(v)}
            pair = witness(p, sec, r.source, sol, proof, Q(1, 2))
            result[k] = {
                "section": sec,
                "direction": strings(v),
                "ratio": "1/2",
                "gap": str(2 * abs(a)),
                **pair,
            }
    return result


def analyze(p, plans, proof):
    # On the open set r != 1 the two-source law has inverse
    # beta^2=(Q_s-Q_other)·x/(1-r), t_j=z_j/(d_j·x).
    # Thus generic relations can be computed in the free-gain chart.
    chart = Design(p.table)
    obs = list(p.observations)
    initial = chart.basis(obs)
    for plan in plans:
        base = chart.basis(initial + plan["add"])
        plan["predict"] = [k for k in p.targets if k not in chart.basis(base + [k])]

    def score(plan):
        return -len(plan["predict"]), plan["cost"]

    best = min(map(score, plans))
    optimal = [i for i, v in enumerate(plans) if score(v) == best]

    def relations(keys):
        basis = chart.basis(keys)
        return {
            k: chart.identity(basis, k, proof)
            for k in p.targets
            if k not in chart.basis([*basis, k])
        }

    generic = {
        "optimal": optimal,
        "initial": relations(obs),
        "proposed": relations(obs + plans[optimal[0]]["add"]),
    }
    robust = minimax(p.table, plans, proof)
    sections = {
        s: section(p, s, proof) for s in sorted({r.source for r in p.table.targets.values()})
    }
    for sol in robust["certificates"]:
        s = p.table.targets[sol["target"]].source
        sol["realization"] = witness(p, sections[s], s, sol, proof)
    robust["sections"] = sections
    robust["fixed_centers"] = all(sec["fixed_centers"] for sec in sections.values())
    return {"generic": generic, "minimax": robust, "persistent": persistent(p, chart, proof)}
