"""Choose one remeasurement before learning its result. Report lower and upper risks."""

from fractions import Fraction as Q

from .calibrate_models import ratio
from .coherence_fit import solve
from .latent_lp import negate
from .latent_models import axis
from .orbit_bands import form, search
from .orbit_cuts import combine, limit
from .orbit_models import check


def hull(pieces):
    if not pieces:
        return None
    a, b = pieces[0]["ends"][0], pieces[-1]["ends"][1]
    return None if a is None or b is None else (Q(b) - Q(a)) / 2


def estimate(rows, square, item, cache, proof):
    """Return L and delta with |(L(W)+const) - y| <= delta on this branch."""
    if item.gain == square:
        return item.f, Q(0)
    box = []
    for name, vec in (("D", square), (item.name, item.f), (item.name + ".gain", item.gain)):
        if vec not in cache:
            ends, certs = limit(rows, vec, proof)
            cache[vec] = (ends, {"name": name, "bounds": certs})
        lo, hi = cache[vec][0]
        if lo is None or hi is None:
            return None
        box.append(((hi + lo) / 2, (hi - lo) / 2))
    (d, e), (f, h), (g, k) = box
    if d <= 0:
        return None
    mid = (item.lo + item.hi) / 2
    width = (item.hi - item.lo) / 2
    vec = combine(g / d, item.f, f / d, item.gain)
    delta = (h * k + e * width) / d
    return combine(1, vec, -mid / d, square), delta


def pair_bound(rows, goal, signal, e, proof):
    """Two compatible actions with a common future answer must pass these cuts."""
    zeros = (Q(0),) * len(goal)
    lifted = [(a + zeros, b) for a, b in rows] + [(zeros + a, b) for a, b in rows]
    f, delta = signal
    gap = f + negate(f)
    lifted.extend([(gap, 2 * (e + delta)), (negate(gap), 2 * (e + delta))])
    sol = solve(lifted, goal + negate(goal), proof, rays=True)
    check("conflict" not in sol)
    value = None if "ray" in sol else Q(sol["value"]) / 2
    return value, {"proxy": list(map(str, f)), "allowance": str(delta), "lp": sol}


def design(p, data, spec, report, states, proof):
    check(isinstance(spec, dict) and spec.keys() == {"target", "errors"})
    target = spec["target"]
    check(target in p.targets)
    r = p.table.targets[target]
    goal = form(r) + (Q(0),)
    errors = spec["errors"]
    check(isinstance(errors, dict) and 1 <= len(errors) <= 12 and errors.keys() <= data.keys())
    widths = {k: ratio(w) for k, w in sorted(errors.items())}
    check(
        all(0 <= 2 * e < data[k][3] - data[k][2] for k, e in widths.items()),
        "Погрешность должна уменьшиться",
    )
    ref = r.source
    parts = states[ref]
    base = report["sources"][ref]
    rec = {"target": target, "status": "unresolved"}
    if target in base["silent"]:
        return rec | {"status": "unbounded", "reason": "silent_direction"}
    if base["status"] != "feasible":
        return rec | {"reason": "need_witness"}
    # The finite-difference estimate spans all branches. A single chart
    # additionally permits a joint two-model LP with the same set of cuts.
    paired = not base["requires_zero_case"] and len(parts) == 1
    if paired:
        _, (strips, rows, _) = parts[0]
        strips = {s.name: s for s in strips}
    square = axis(len(goal), len(goal) - 1)
    baseline = hull(base["outer"][target])
    cache = {}
    candidates = {}
    for k, e in widths.items():
        info = {}
        best = baseline
        approx = estimate(rows, square, strips[k], cache, proof) if paired else None
        if approx is not None:
            val, info["certificate"] = pair_bound(rows, goal, approx, e, proof)
            if val is not None and (best is None or val < best):
                best = val
        for idx, law in enumerate(report["laws"].get(target, [])):
            if not law["safe"]:
                continue
            pieces = {
                j: max(abs(Q(x)) for x in interval)
                * (e if k == j else (data[j][3] - data[j][2]) / 2)
                for j, interval in law["secant"].items()
            }
            total = sum(pieces.values(), Q(0))
            info.setdefault("formulas", {})[str(idx)] = str(total)
            if best is None or total < best:
                best = total
        # Any one answer gives a lower bound on worst-case ambiguity.
        # Use only the old band center. No future observations enter the search.
        s, a, lo, hi = data[k]
        center = (lo + hi) / 2
        trial = data | {k: (s, a, center - e, center + e)}
        case = search(p, trial, ref, {target: goal}, proof)
        lower = hull(case["inner"][target])
        info.update(
            center=str(center),
            trial=case,
            lower=str(lower or 0),
            upper=str(best) if best is not None else None,
        )
        check(best is None or Q(info["lower"]) <= best)
        candidates[k] = info
    certified = [
        k
        for k, v in candidates.items()
        if v["upper"] is not None
        and all(k == j or Q(v["upper"]) < Q(w["lower"]) for j, w in candidates.items())
    ]
    if proof and certified:
        winner = certified[0]
        for k, info in candidates.items():
            if k != winner:
                proof.strict(Q(candidates[winner]["upper"]), Q(info["lower"]))
    return rec | {
        "candidates": candidates,
        "boxes": [v[1] for v in cache.values()],
        "status": "unique" if certified else "unresolved",
        "best": certified[0] if certified else None,
    }
