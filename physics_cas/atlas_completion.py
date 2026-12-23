"""Sharp angular speed bound and rational symplectic completions of aligned data."""

from dataclasses import dataclass

import sympy as sp

from .causality_symbol import check, inertia, negative, pairing, strings
from .uplift_system import encode


def omega(m):
    eye = sp.eye(m)
    zero = sp.zeros(m)
    return zero.row_join(eye).col_join((-eye).row_join(zero))


def realify(M, N):
    """Real quadratic form of the Hermitian M + i N."""
    return M.row_join(-N).col_join(N.row_join(M))


def frame(x, p):
    """Rational symplectic basis starting with the plane fixed by the observations."""
    m = x.rows // 2
    J = omega(m)
    c = x.dot(p)
    check(c > 0, "Нужен ненулевой фон с положительным скалярным произведением")
    a, b = x, -J * p / c
    pairs = [(a, b)]
    remaining = list(sp.eye(2 * m).columnspace())
    while len(pairs) < m:
        remaining = [z + a * b.dot(J * z) - b * a.dot(J * z) for z in remaining]
        a = next(t for t in remaining if not t.is_zero_matrix)
        b = next(t for t in remaining if a.dot(J * t))
        b = b / a.dot(J * b)
        pairs.append((a, b))
    S = sp.Matrix.hstack(*(z for pair in pairs for z in pair))
    check(S.T * J * S == sp.diag(*([omega(1)] * m)))
    return S


def remainder(V, J):
    """Schur complement of the real form of V + iJ."""
    return V + J * V.inv() * J


def purify(V, J, reverse=False):
    """Descend one complex rank at a time without floating-point roots."""
    check(negative(realify(V, J)) is None)
    steps = []
    while True:
        D = remainder(V, J)
        if D.is_zero_matrix:
            break
        pivots = [k for k in range(D.rows) if D[k, k] > 0]
        check(pivots and len(steps) < V.rows // 2)
        k = pivots[-1 if reverse else 0]
        steps.append({"pivot": k, "column": strings(D[:, k])})
        V = V - D[:, k] * D[k, :] / D[k, k]
        check(negative(realify(V, J)) is None)
    check(V * J * V == J)
    return V, steps


def schur(B):
    """Short B to the last coordinates, allowing a singular leading 2x2 block."""
    pivots = B[:2, :2].rref()[1]
    rest = B[2:, 2:]
    if not pivots:
        check(B[:2, 2:].is_zero_matrix)
        return rest
    rows = list(pivots)
    cross = B[rows, 2:]
    solution = B.extract(rows, rows).inv() * cross
    check(B[:2, rows] * solution == B[:2, 2:])
    return rest - cross.T * solution


@dataclass(frozen=True)
class Bound:
    x: sp.Matrix
    p: sp.Matrix
    G: sp.Matrix
    S: sp.Matrix
    inv: sp.Matrix
    fixed: sp.Matrix
    imag: sp.Matrix

    def at(self, t):
        return realify(t * self.inv - self.fixed, self.imag)

    def polynomial(self):
        """The largest root is the least possible maximum squared angular speed."""
        z = sp.Symbol("z")
        poly = sp.Poly(
            ((self.fixed + sp.I * self.imag) * (self.S.T * self.G * self.S)).charpoly(z).as_expr(),
            z,
            domain=sp.QQ,
        )
        roots = poly.intervals(eps=sp.Rational(1, 10**9))
        check(sum(n for _, n in roots) == self.G.rows)
        lo, hi = roots[-1][0]
        check(hi > 0)
        return {
            "polynomial": str(sp.factor(poly.as_expr())),
            "largest": strings([lo, hi]),
            "multiplicity": roots[-1][1],
        }

    def solve(self, t):
        check(t > 0)
        form = self.at(t)
        bad = negative(form)
        if bad is not None:
            return {
                "cap": str(t),
                "status": "excluded",
                "direction": strings(bad),
                "value": str(pairing(bad, form)),
            }, []
        J = self.imag[2:, 2:]
        V = schur(t * self.inv - self.fixed)
        candidates = []
        paths = []
        back = self.S.inv()
        for reverse in (False, True):
            pure, path = purify(V, J, reverse)
            A = back.T * sp.diag(self.fixed[:2, :2].inv(), pure.inv()) * back
            if any(A == old for old in candidates):
                break
            check(A * self.x == self.p and A == A.T)
            sym = omega(A.rows // 2)
            check(A * sym * A == sym and inertia(A)["positive"] == A.rows)
            check(negative(t * A - self.G) is None)
            candidates.append(A)
            paths.append(path)
            if not path:
                break
        return {
            "cap": str(t),
            "status": "feasible",
            "upper": encode(V.tolist()),
            "steps": paths,
            "unique_even": not paths[0],
        }, candidates


def bound(x, p, G):
    n = G.rows
    check(n >= 2 and n % 2 == 0 and G == G.T and x.shape == p.shape == (n, 1))
    check(inertia(G)["positive"] == n, "Требуется положительная продольная энергия")
    S = frame(x, p)
    c = x.dot(p)
    fixed = sp.diag(1 / c, c, *([0] * (n - 2)))
    imag = sp.diag(sp.zeros(2), *([omega(1)] * (n // 2 - 1)))
    return Bound(x, p, G, S, (S.T * G * S).inv(), fixed, imag)
