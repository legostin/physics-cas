"""Eliminate one common scale using repeated measurements across sources."""

from fractions import Fraction as Q

import sympy as sp

from .coherence_rank import pivots
from .contrast import dot
from .orbit_models import check
from .orbit_resolution import contrast


def linear(form, data):
    lo = hi = Q(0)
    for k, c in form.items():
        a, b = data[k][-2:]
        lo += min(c * a, c * b)
        hi += max(c * a, c * b)
    return lo, hi


def compact(weights):
    return {k: str(v) for k, v in sorted(weights.items()) if v}


def laws(p, data, proof=None):
    # Normalize proportional rows. Within a family, all measured differences
    # share the same factor a·v, including when a source has zero charge.
    groups = {}
    for name, (s, row, lo, hi) in sorted(data.items()):
        scale = next((x for x in row if x), None)
        if scale:
            key = tuple(x / scale for x in row)
            groups.setdefault(key, {}).setdefault(s, (name, scale))
    out = {}
    for k, r in p.table.targets.items():
        local = {j: a for j, (s, a, lo, hi) in sorted(data.items()) if s == r.source}
        target = tuple(map(Q, r.band.row))
        for group in groups.values():
            if not local or len(group) < 3:
                continue
            entries = sorted(group)
            base = entries[0]
            contrasts = [contrast(p, s, base) for s in entries[1:]]
            rows = [*local.values(), *contrasts]
            m = sp.Matrix(rows).T
            cols = list(pivots(m))
            if len(pivots(m.row_join(sp.Matrix(target)))) != len(cols):
                continue
            values = m[:, cols].gauss_jordan_solve(sp.Matrix(target))[0]
            coeffs = dict(zip(cols, map(Q, values), strict=True))
            solution = [coeffs.get(i, Q(0)) for i in range(len(rows))]

            def split(x, local=local, entries=entries, group=group, base=base):
                u = dict(zip(local, x[: len(local)], strict=True))
                w = {}
                for s, d in zip(entries[1:], x[len(local) :], strict=True):
                    for t, c in ((s, d), (base, -d)):
                        name, scale = group[t]
                        w[name] = w.get(name, Q(0)) + c / scale
                return u, w

            d, b = split(solution)
            if not any(b.values()):
                continue
            for vector in m.nullspace():
                c, w = split(list(map(Q, vector)))
                if not any(w.values()) or not any(
                    dot(c.values(), col) for col in zip(*local.values())
                ):
                    continue
                lo, hi = linear(w, data)

                # D*T = D*d - b*c. Verify identities independently in the
                # lifted coordinates, before any division by an observed value.
                def action(weights, local=local):
                    return tuple(
                        dot(weights.values(), col) for col in zip(*local.values(), strict=True)
                    )

                def source(weights, group=group):
                    return tuple(
                        sum(
                            weights.get(n, 0) * scale * p.charges[s][i]
                            for s, (n, scale) in group.items()
                        )
                        for i in range(len(p.table.channels))
                    )

                check(all(x + y == t for x, y, t in zip(action(d), source(b), target, strict=True)))
                check(all(x + y == 0 for x, y in zip(action(c), source(w), strict=True)))
                check(
                    all(
                        sum(weights.get(n, 0) * scale for n, scale in group.values()) == 0
                        for weights in (w, b)
                    )
                )
                if proof:
                    proof.measured(p, k, d, b, c, w)
                out.setdefault(k, []).append(
                    {
                        "local": compact(d),
                        "difference": compact(b),
                        "projection": compact(c),
                        "denominator": compact(w),
                        "range": [str(lo), str(hi)],
                        "safe": not lo <= 0 <= hi,
                        "secant": sensitivity(data, d, b, c, w, (lo, hi))
                        if not lo <= 0 <= hi
                        else {},
                    }
                )
    return out


def sensitivity(data, d, b, c, w, interval):
    """Enclose finite differences of d-b*c/w without a derivative approximation."""

    def quot(weights):
        values = [x / y for x in linear(weights, data) for y in interval]
        return min(values), max(values)

    first, second = quot(c), quot(b)
    factors = {}
    for k in data:
        # A bilinear function on a rectangle attains both extrema at corners.
        vals = [
            d.get(k, 0) - b.get(k, 0) * u - c.get(k, 0) * v + w.get(k, 0) * u * v
            for u in first
            for v in second
        ]
        factors[k] = list(map(str, (min(vals), max(vals))))
    return factors
