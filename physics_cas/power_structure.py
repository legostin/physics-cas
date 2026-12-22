"""A calibration-free sufficient test using three coefficient rows."""

from itertools import combinations

import sympy as sp

from .response_models import q, z
from .response_search import pair_names


def columns(a, b, mode):
    # Even identically spelled coefficients in rival actions vary independently.
    params = sp.symbols(f"x0:{len(a.params) + len(b.params)}")

    def forms(m, start):
        sub = dict(zip(m.params, params[start : start + len(m.params)], strict=True))
        return m.channels[mode].xreplace(sub), m.det.xreplace(sub)

    n, d = forms(a, 0)
    m, e = forms(b, len(a.params))
    return params, (n * e, m * d, d * e)


def obstruction(a, b, mode, x):
    if not a.regular(x) or not b.regular(x):
        return {"status": "undefined"}
    params, cols = columns(a, b, mode)
    polys = [sp.Poly(c.subs(q, x), z) for c in cols]
    if polys[2].is_zero:
        return {"status": "undefined"}
    size = 1 + int(max(c.degree() for c in polys))
    limits = a.bounds + b.bounds
    # Static coefficient and high-frequency tail are often decisive.
    indices = [0, *range(size - 1, 0, -1)]
    rows = [[p.nth(i) for p in polys] for i in range(size)]
    for chosen in combinations(indices, 3):
        mat = sp.Matrix([rows[i] for i in chosen])
        det = mat.det().expand()
        if not det:
            continue
        needs = []
        if params:
            f = sp.Poly(det, *params, domain=sp.QQ)
            sign = sp.sign(f.TC())
            if not sign or any(c * sign < 0 for c in f.coeffs()):
                continue
            needs = [i for i in range(len(params)) if any(t[i] % 2 for t in f.monoms())]
            if any(limits[i].lo < 0 for i in needs):
                continue
        return {
            "status": "separated",
            "count": size,
            "rows": list(chosen),
            "minor": str(sp.factor(det)),
            "nonnegative": list(map(str, [params[i] for i in needs])),
        }
    return {"status": "unresolved"}


def compare(p):
    out = {}
    for u, v, key in pair_names(p.models):
        a, b = p.models[u], p.models[v]
        pair = {}
        for mode in a.channels:
            params, (l, r, _) = columns(a, b, mode)
            names = [k + "." + str(x) for k, m in [(u, a), (v, b)] for x in m.params]
            identical = not (l - r).expand()
            pair[mode] = {
                "variables": dict(zip(map(str, params), names, strict=True)),
                "identity": bool(identical),
                "slices": {str(x): obstruction(a, b, mode, x) for x in p.slices if not identical},
            }
        out[key] = pair
    return out
