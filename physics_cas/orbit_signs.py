"""Exact coordinate sign flips, including disconnected alternatives missed by derivatives."""

import sympy as sp


def analyze(p, plans, proof):
    x = p.variables

    # A polynomial is even under a chosen set of flips exactly when
    # each of its monomials contains an even total power of those variables.
    def mask(powers):
        return sum((w % 2) << i for i, w in enumerate(powers))

    odd = {k: {mask(v) for v in sp.Poly(f, *x).monoms()} - {0} for k, f in p.functions.items()}

    def unchanged(k, bits):
        return all(not ((bits & m).bit_count() % 2) for m in odd[k])

    candidates = {i for i in range(1, 1 << len(x)) if all(unchanged(k, i) for k in p.observations)}
    good = {k: {i for i in candidates if unchanged(k, i)} for k in (*p.probes, *p.targets)}

    def allowed(add):
        return candidates.intersection(*(good[k] for k in add))

    for plan in plans:
        flips = allowed(plan["add"])
        plan["sign_alternatives"] = len(flips)
        plan["protected"] = [k for k in plan["fixed"] if flips <= good[k]]

    def generators(bits, keys):
        span = {0}
        result = []
        for i in sorted(bits):
            if i in span:
                continue
            span |= {w ^ i for w in span}
            sub = {v: -v for j, v in enumerate(x) if i & (1 << j)}
            changed = [k for k in p.targets if i not in good[k]]
            result.append({"negate": list(map(str, sub)), "changed": changed})
            if proof:
                proof.motion(
                    p,
                    keys,
                    None,
                    sub,
                    {
                        k: sp.expand(p.functions[k].xreplace(sub) - p.functions[k])
                        for k in p.targets
                    },
                    {},
                )
        return result

    def score(plan):
        return -len(plan["protected"]), plan["cost"]

    best = min(map(score, plans))
    return {
        "initial": generators(candidates, p.observations),
        "with_probes": generators(allowed(p.probes), (*p.observations, *p.probes)),
        "optimal": [i for i, r in enumerate(plans) if score(r) == best],
    }
