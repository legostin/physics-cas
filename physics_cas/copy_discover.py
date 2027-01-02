"""Recover equations for the trace-free square via the platform's identity solver."""

from copy import deepcopy
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import prod

import sympy as sp

from .copy_algebra import check
from .spectral_relations import search

COORDS = "xyuvw"
PAIRS = tuple(combinations(range(5), 2))
PARAMETRIZATION = {
    "latent": ["a", "b", "c"],
    "degree": 3,
    "outputs": {
        "x": "(2*a*a-b*b-c*c)/3",
        "y": "(2*b*b-a*a-c*c)/3",
        "u": "a*b",
        "v": "a*c",
        "w": "b*c",
    },
}


def expressions():
    x, y, u, v, w = sp.symbols("x y u v w")
    q = sp.Matrix([[x, u, v], [u, y, w], [v, w, -x - y]])
    dr = q * q - sp.eye(3) * sp.trace(q * q) / 3
    z = [x, y, u, v, w]
    f = [dr[0, 0], dr[1, 1], dr[0, 1], dr[0, 2], dr[1, 2]]
    return z, [sp.expand(z[i] * f[j] - z[j] * f[i]) for i, j in PAIRS]


def basis_polys(laws, z):
    by_name = dict(zip(COORDS, z, strict=True))
    return [sum(k * sp.prod(by_name[name] for name in word) for k, word in law) for law in laws]


def components(polys, z):
    rows = [sp.Poly(p, *z, domain=sp.QQ) for p in polys]
    words = [sp.prod(idx) for idx in combinations_with_replacement(z, 3)]
    return sp.Matrix([[p.coeff_monomial(w) for w in words] for p in rows])


def translate(src, dst):
    """Express each destination row in independent source rows and verify the map."""
    rows = list(src.T.rref()[1])
    basis = src[rows, :]
    cols = list(basis.rref()[1])
    coeff = dst[:, cols] * basis[:, cols].inv()
    check(coeff * basis == dst, "Базисы задают разные пространства")
    return {"rows": rows, "coefficients": [list(map(str, row)) for row in coeff.tolist()]}


def discover(data):
    check(data == {"mode": "discover"})
    layers = search(PARAMETRIZATION)
    z, wedges = expressions()
    found = basis_polys(layers[-1]["new"], z)
    learned = components(found, z)
    target = components(wedges, z)
    return {
        "status": "equivalent",
        "map": deepcopy(PARAMETRIZATION),
        "search": layers,
        "coordinates": list(COORDS),
        "wedges": [list(p) for p in PAIRS],
        "laws_from_wedges": translate(target, learned),
        "wedges_from_laws": translate(learned, target),
    }


def verify(r):
    # Rebuild the quadratic readout directly from a vector, independently of
    # the expression parser. Test identities and the two maps as polynomials.
    z, wedges = expressions()
    laws = basis_polys(r["search"][-1]["new"], z)
    s = sp.Matrix(sp.symbols("a b c"))
    q = s * s.T - sp.eye(3) * s.dot(s) / 3
    subst = dict(zip(z, [q[0, 0], q[1, 1], q[0, 1], q[0, 2], q[1, 2]], strict=True))
    for row in laws:
        check(sp.expand(row.xreplace(subst)) == 0)
    check(components(laws, z).rank() == len(laws) == 7)
    for src, dst, key in ((laws, wedges, "wedges_from_laws"), (wedges, laws, "laws_from_wedges")):
        change = r[key]
        for row, poly in zip(change["coefficients"], dst, strict=True):
            terms = zip(row, change["rows"], strict=True)
            expr = sum(sp.Rational(v) * src[k] for v, k in terms)
            check(sp.expand(expr - poly) == 0, "Замена базиса не согласована с многочленами")


@lru_cache(maxsize=1)
def learned():
    """Keep the reusable evaluation form immutable."""
    layers = search(PARAMETRIZATION)
    return tuple(tuple((c, tuple(w)) for c, w in law) for law in layers[-1]["new"])


def evaluate(q):
    from .copy_algebra import pair

    values = [q[0][0], q[1][1], q[0][1], q[0][2], q[1][2]]
    env = dict(zip(COORDS, values, strict=True))
    res = [sum(c * prod(env[name] for name in w) for c, w in row) for row in learned()]
    return [pair(v) for v in res]
