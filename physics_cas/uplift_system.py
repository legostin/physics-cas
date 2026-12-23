"""Reconstruct a 5D gauge kinetic form and symmetric Chern–Simons tensor over Q."""

from dataclasses import dataclass
from itertools import combinations_with_replacement as tuples

import sympy as sp

from .bridge_models import num


def check(ok, message="Проверьте входные данные uplift"):
    if not ok:
        raise ValueError(message)


def number(v):
    return sp.Rational(num(v))


def vector(raw, size):
    check(isinstance(raw, list) and len(raw) == size)
    return tuple(map(number, raw))


def encode(rows):
    return [list(map(str, row)) for row in rows]


def unit(size):
    return tuple(tuple(map(sp.Integer, row)) for row in sp.eye(size).tolist())


def polarizations(n):
    """An unisolvent set for the homogeneous quadratic residuals."""
    e = unit(2 * n)
    return e + tuple(
        tuple(a + b for a, b in zip(e[i], e[j], strict=True))
        for i in range(2 * n)
        for j in range(i)
    )


def dual(v):
    # Coefficients of *F with *^2 = -1. Coordinates ordered E1,P1,E2,P2,...
    return tuple(t for i in range(0, len(v), 2) for t in (-v[i + 1], v[i]))


def dot(a, b):
    return sum((x * y for x, y in zip(a, b, strict=True)), sp.S.Zero)


def charges(row, v):
    return (
        dot(row[::2], v[::2]) - dot(row[1::2], v[1::2]),
        dot(row[::2], v[1::2]) + dot(row[1::2], v[::2]),
    )


def name(idx):
    return ("G" if len(idx) == 2 else "C") + "_" + "_".join(str(j + 1) for j in idx)


def slots(m, cs):
    return tuple(tuples(range(m), 2)) + (tuple(tuples(range(m), 3)) if cs else ())


@dataclass(frozen=True)
class Equation:
    kind: str
    row: tuple
    rhs: sp.Rational

    def residual(self, params):
        return dot(self.row, params) - self.rhs


@dataclass(frozen=True)
class Reduction:
    n: int
    twist: tuple
    basis: tuple
    chern: bool

    @property
    def m(self):
        return len(self.basis)

    @property
    def slots(self):
        return slots(self.m, self.chern)

    def evaluate(self, v, *, einstein_only=False):
        """Einstein sum, internal radius and one vertical gauge equation per field."""
        a, d = charges(self.twist, v)
        modes = [charges(b, v) for b in self.basis]
        terms = self.slots
        where = {key: k for k, key in enumerate(terms)}

        def blank():
            return [sp.S.Zero] * len(terms)

        stress, radius = blank(), blank()
        gauge = [blank() for _ in modes]
        for i, (u, b) in enumerate(modes):
            for j, (x, y) in enumerate(modes):
                k = where[tuple(sorted((i, j)))]
                stress[k] += u * x + b * y
                radius[k] += b * y - u * x
                if not einstein_only:
                    gauge[i][k] += d * y - a * x
                    if self.chern:
                        for l, (z, w) in enumerate(modes):
                            gauge[i][where[tuple(sorted((i, j, l)))]] -= x * w + y * z
        yield Equation("stress", tuple(stress), 4 * dot(v, v) - a * a - d * d)
        yield Equation("radius", tuple(radius), 3 * (a * a - d * d))
        if not einstein_only:
            for i, line in enumerate(gauge):
                yield Equation(f"gauge_{i + 1}", tuple(line), sp.S.Zero)

    def system(self, points, *, einstein_only=False):
        return [eq for v in points for eq in self.evaluate(v, einstein_only=einstein_only)]

    def split(self, params):
        values = dict(zip(self.slots, params, strict=True))
        g = sp.Matrix(self.m, self.m, lambda i, j: values[tuple(sorted((i, j)))])
        c = {idx: z for idx, z in values.items() if len(idx) == 3 and z}
        return g, c

    def action(self, params):
        g, c = self.split(params)
        return {
            "kinetic": encode(g.tolist()),
            "chern": {name(k): str(v) for k, v in c.items()},
            "minors": [str(g[:i, :i].det()) for i in range(1, self.m + 1)],
        }


def matrix(rows):
    return sp.Matrix([q.row + (q.rhs,) for q in rows])


def linear(rows):
    """Return one affine solution and the exact homogeneous kernel."""
    tab = matrix(rows)
    m = tab.cols - 1
    reduced, pivots = tab.rref()
    if m in pivots:
        return None, None
    x = [sp.S.Zero] * m
    for i, k in enumerate(pivots):
        x[k] = reduced[i, m]
    basis = []
    for j in range(m):
        if j in pivots:
            continue
        v = [sp.S.Zero] * m
        v[j] = sp.S.One
        for i, k in enumerate(pivots):
            v[k] = -reduced[i, j]
        basis.append(tuple(v))
    return tuple(x), basis


def rank(rows):
    if not rows or not rows[0].row:
        return 0
    return len(matrix(rows)[:, :-1].rref()[1])


def contradiction(rows):
    """Independent equations and a final incompatible row give 0 = 1."""
    a = matrix(rows)
    keep = a.T.rref()[1]
    sub = a[list(keep), :]
    weights = sub.T.gauss_jordan_solve(sp.eye(a.cols)[:, -1])[0]
    return {str(i): str(w) for i, w in zip(keep, weights, strict=True) if w}


def derive(n, twist):
    """Solve for the metric on all 2n field directions BEFORE choosing a lift."""
    full = Reduction(n, twist, unit(2 * n), False)
    answer, free = linear(full.system(polarizations(n), einstein_only=True))
    check(answer is not None and not free)
    gram, _ = full.split(answer)
    normal, pivots = gram.rref()
    return gram, tuple(tuple(normal.row(i)) for i in range(len(pivots)))


def read(spec):
    check(
        isinstance(spec, dict)
        and {"fields"}
        <= set(spec)
        <= {"fields", "twist", "forms", "chern", "train", "menu", "test"}
    )
    n = spec["fields"]
    check(type(n) is int and 1 <= n <= 4)
    twist = vector(spec.get("twist", ["1"] + ["0"] * (2 * n - 1)), 2 * n)
    chern = spec.get("chern", True)
    check(type(chern) is bool)
    gram, rows = derive(n, twist)
    if "forms" in spec:
        check(isinstance(spec["forms"], list) and len(spec["forms"]) <= 2 * n)
        rows = tuple(vector(v, 2 * n) for v in spec["forms"])
        check(not rows or sp.Matrix(rows).rank() == len(rows), "Нужны независимые пятимерные формы")
    return Reduction(n, twist, rows, chern), gram
