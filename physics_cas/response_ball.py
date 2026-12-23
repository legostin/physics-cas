"""Exact matrix interpolation and experiment design for paired inputs.

The unknown real symmetric X anticommutes with the canonical J. A symmetric
upper bound and full input/output columns describe a closed matrix ball.
All design costs use the Euclidean operator norm in the supplied coordinates.
"""

from dataclasses import dataclass
from itertools import combinations

import sympy as sp

from .atlas_completion import omega
from .causality_symbol import check, negative, pairing, strings
from .uplift_system import encode


def even(M, J):
    return (M + J * M * J.T) / 2


def violation(M):
    w = negative(M)
    if w is None:
        return None
    return {"direction": strings(w), "value": str(pairing(w, M))}


def floor(columns, block):
    """D K^+ Dᵀ using an invertible principal minor of the PSD block K."""
    idx = list(block.rref()[1])
    if not idx:
        check(columns.is_zero_matrix)
        return sp.zeros(columns.rows)
    D = columns[:, idx]
    solution = block.extract(idx, idx).inv() * D.T
    check(block[:, idx] * solution == columns.T)
    return D * solution


@dataclass(frozen=True)
class Ball:
    center: sp.Matrix
    radius: sp.Matrix

    def __post_init__(self):
        X, C = self.center, self.radius
        J = omega(X.rows // 2)
        check(X.shape == C.shape == J.shape and X == X.T and C == C.T)
        check(X * J == -J * X and C * J == J * C and negative(C) is None)

    @property
    def pairs(self):
        return self.radius.rank() // 2

    def forecast(self, u):
        """The reply lies in center*u + {y : yyᵀ ≤ scale*C}."""
        return {"mean": strings(self.center * u), "scale": str(pairing(u, self.radius))}

    def endpoints(self, u):
        """Two witnesses attaining the sharp limits of uᵀXu."""
        C = self.radius
        a = C * u
        t = a.dot(u)
        if not t:
            return (self.center,)
        b = omega(C.rows // 2) * a
        delta = (a * a.T - b * b.T) / t
        check(delta * u == a and negative(C - delta) is None and negative(C + delta) is None)
        return self.center - delta, self.center + delta

    def observe(self, u, reply):
        """Intersect with Xu=reply, or return a separating scalar inequality."""
        X, C = self.center, self.radius
        J = omega(C.rows // 2)
        y = reply - X * u
        bad = violation(pairing(u, C) * C - y * y.T)
        if bad:
            return None, bad
        if y.is_zero_matrix and (C * u).is_zero_matrix:
            return self, None
        # C - (X_new - X) is PSD. Both of its columns on this pair are known.
        Z = u.row_join(J * u)
        D = C * Z - y.row_join(-J * y)
        K = Z.T * D
        check(negative(K) is None)
        L = floor(D, K)
        H = even(L, J)
        post = Ball(X + H - L, C - H)
        check(post.center * u == reply and (post.radius * u).is_zero_matrix)
        return post, None


def initialize(upper):
    check(upper.rows >= 2 and upper.rows % 2 == 0 and upper == upper.T)
    C = even(upper, omega(upper.rows // 2))
    bad = violation(C)
    if bad:
        return None, bad
    return Ball(upper - C, C), None


def residual(C, directions):
    """Worst posterior radius for a fixed design. The center reply attains it."""
    if not directions:
        return C
    J = omega(C.rows // 2)
    U = sp.Matrix.hstack(*directions)
    Z = U.row_join(J * U)
    return C - floor(C * Z, Z.T * C * Z)


def spectrum(C):
    """One real characteristic root per complex dimension."""
    z = sp.Symbol("z")
    m = C.rows // 2
    H = C[:m, :m] + sp.I * C[m:, :m]
    poly = sp.Poly(H.charpoly(z).as_expr(), z, domain=sp.QQ)
    check(poly**2 == sp.Poly(C.charpoly(z).as_expr(), z, domain=sp.QQ))
    return poly


def design(ball, menu):
    """Minimax over all subsets of the menu, including adaptive strategies."""
    C = ball.radius
    k = ball.pairs
    cases = {}
    unique = {}
    for s in range(min(k, len(menu)) + 1):
        for keys in combinations(sorted(menu), s):
            R = residual(C, [menu[a] for a in keys])
            poly = spectrum(R)
            cases[keys] = (unique.setdefault(poly, len(unique)), R)
    # Simultaneously isolate all roots. Shared or nearly coincident maximum
    # eigenvalues must be ordered without a numerical tie tolerance.
    roots = sp.intervals(list(unique), eps=sp.Rational(1, 10**10))
    largest = {}
    free = []
    for i, (interval, counts) in enumerate(roots):
        for j, mult in counts.items():
            largest[j] = i
            if j == 0 and interval[1] > 0:
                free.extend([strings(interval)] * mult)
    check(len(free) == k and len(largest) == len(unique))
    best = []
    for s in range(min(k, len(menu)) + 1):

        def score(keys):
            index, R = cases[keys]
            # Among equally informative designs favor a larger normalized signal.
            scale = sum(pairing(menu[k], C) / menu[k].dot(menu[k]) for k in keys)
            return largest[index], R.trace(), len(keys), -scale, keys

        keys = min((a for a in cases if len(a) <= s), key=score)
        index, R = cases[keys]
        best.append(
            {
                "budget": s,
                "probes": list(keys),
                "error": strings(roots[largest[index]][0]),
                "polynomial": str(sp.factor(spectrum(R).as_expr())),
                "remaining_pairs": R.rank() // 2,
            }
        )
    return {
        "free_error": list(reversed(free)) + [["0", "0"]],
        "menu": best,
        "subsets": len(cases),
    }


def constraints(ball):
    return {
        "center": encode(ball.center.tolist()),
        "radius": encode(ball.radius.tolist()),
        "pairs": ball.pairs,
        "parameters": ball.pairs * (ball.pairs + 1),
    }
